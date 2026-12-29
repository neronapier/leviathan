//! Sentencias de GML en texto.
use super::bytecode::{Codigo, Ins, texto};
use super::eleva::{E, S, limpio, numero, recorre};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

/// Nombres de los recursos del juego, por clase.
#[derive(Default)]
pub struct Recursos {
    pub objetos: Vec<String>,
    pub sprites: Vec<String>,
    pub sonidos: Vec<String>,
    pub salas: Vec<String>,
    pub rutas: Vec<String>,
    pub guiones: Vec<String>,
    pub fuentes: Vec<String>,
    pub sombreadores: Vec<String>,
    pub lineas: Vec<String>,
    /// Desde GameMaker Studio 2 las comillas y los saltos se escapan.
    pub escapes: bool,
    /// Clases de las referencias desde 2024; en las anteriores solo son seguras las cuatro primeras.
    pub nuevas: bool,
}
impl Recursos {
    fn referencia(&self, n: u32) -> Option<&str> {
        let v = match (n >> 24, self.nuevas) {
            (0, _) => &self.objetos,
            (1, _) => &self.sprites,
            (2, _) => &self.sonidos,
            (3, _) => &self.salas,
            (4, true) => &self.rutas,
            (5, true) => &self.guiones,
            (6, true) => &self.fuentes,
            (7, true) => &self.lineas,
            (8, true) => &self.sombreadores,
            _ => return None,
        };
        nombre(v, (n & 0xff_ffff) as i64)
    }
}
fn nombre(v: &[String], n: i64) -> Option<&str> {
    usize::try_from(n).ok().and_then(|n| v.get(n)).filter(|t| es_nombre(t)).map(|x| &**x)
}
pub fn es_nombre(t: &str) -> bool {
    t.bytes().next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_') && t.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
/// Nombre con que el código cita a una función.
pub fn funcion(t: &str) -> &str {
    let t = t.strip_prefix("gml_Script_").or(t.strip_prefix("gml_GlobalScript_")).unwrap_or(t);
    t.split('@').next().filter(|x| !x.is_empty()).unwrap_or(t)
}
/// Código de una función ya traducido, o por qué no se pudo.
pub struct Cuerpo {
    pub s: Result<Vec<S>, String>,
    pub ini: usize,
    pub fin: usize,
}
pub struct Escribe<'a> {
    pub r: &'a Recursos,
    pub codigos: &'a [Codigo],
    pub cuerpos: &'a HashMap<usize, Cuerpo>,
    pub ins: &'a [Ins],
    /// Variables locales de la función en curso, y las que ya se han declarado.
    locales: HashSet<String>,
    declaradas: HashSet<String>,
    sueltas: Vec<String>,
    /// Sangría en curso.
    hondo: usize,
    /// Funciones dentro de funciones.
    nivel: usize,
    estatico: bool,
    /// Cada función se escribe una vez; después solo se nombra.
    escritas: HashSet<usize>,
}
fn sangra(o: &mut String, h: usize) {
    (0..h).for_each(|_| o.push_str("    "));
}
fn tiene_sigue(s: &[S]) -> bool {
    s.iter().any(|s| match s {
        S::Sigue => true,
        S::Si(_, a, b) => tiene_sigue(a) || tiene_sigue(b),
        S::Segun(_, v) => v.iter().any(|x| tiene_sigue(&x.1)),
        S::Prueba(a, _, b, c) => tiene_sigue(a) || tiene_sigue(b) || tiene_sigue(c),
        S::Estatico(a) => tiene_sigue(a),
        _ => false,
    })
}
fn destino(s: &S) -> Option<&E> {
    match s {
        S::Asigna(l @ E::Var(..), ..) => Some(l),
        S::Expr(E::Suma1(l, ..)) => Some(l),
        _ => None,
    }
}
impl<'a> Escribe<'a> {
    pub fn nuevo(r: &'a Recursos, codigos: &'a [Codigo], cuerpos: &'a HashMap<usize, Cuerpo>, ins: &'a [Ins]) -> Self {
        Escribe { r, codigos, cuerpos, ins, locales: HashSet::new(), declaradas: HashSet::new(), sueltas: vec![], hondo: 0, nivel: 0, estatico: false, escritas: HashSet::new() }
    }
    /// Cuerpo completo de un código, con sus variables locales declaradas.
    pub fn cuerpo(&mut self, k: usize, h: usize) -> String {
        let Some(c) = self.cuerpos.get(&k) else { return String::new() };
        let mut o = String::new();
        match &c.s {
            Ok(s) => {
                let mut l = HashSet::new();
                mira(s, &mut |e| if let E::Var(-7, n) = e { l.insert(n.clone()); });
                let antes = (std::mem::replace(&mut self.locales, l), std::mem::take(&mut self.declaradas), std::mem::take(&mut self.sueltas));
                let mut t = String::new();
                self.lista(s, h, &mut t);
                self.sueltas.retain(|x| es_nombre(x));
                if !self.sueltas.is_empty() {
                    sangra(&mut o, h);
                    _ = writeln!(o, "var {};", self.sueltas.join(", "));
                }
                o += &t;
                (self.locales, self.declaradas, self.sueltas) = antes;
            }
            Err(e) => {
                sangra(&mut o, h);
                _ = writeln!(o, "/* Sin traducir: {}. Código intermedio:", e.replace("*/", "* /"));
                // Las funciones de dentro pueden estar bien: van aparte.
                let mut hijas = vec![];
                let mut i = c.ini;
                while i < c.fin {
                    sangra(&mut o, h);
                    if i > c.ini && let Some((k, x)) = self.cuerpos.iter().find(|x| x.1.ini == i && x.1.fin > i) {
                        _ = writeln!(o, "<función {}>", funcion(&self.codigos[*k].nombre));
                        hijas.push(*k);
                        i = x.fin;
                    } else {
                        _ = writeln!(o, "{}", texto(&self.ins[i]).replace("*/", "* /"));
                        i += 1;
                    }
                }
                sangra(&mut o, h);
                o.push_str("*/\n");
                self.hondo = h;
                for k in hijas {
                    let n = funcion(&self.codigos[k].nombre).to_string();
                    sangra(&mut o, h);
                    o += &self.funcion(k, &n, false);
                    o.push('\n');
                }
            }
        }
        o
    }
    fn var(&mut self, d: i16, n: &str) -> String {
        match d {
            -7 => {
                if self.declaradas.insert(n.into()) {
                    self.sueltas.push(n.into());
                }
                n.into()
            }
            -5 => format!("global.{n}"),
            -2 => format!("other.{n}"),
            -3 => format!("all.{n}"),
            // Un nombre igual al de una local obliga a decir de quién es.
            -1 if self.locales.contains(n) => format!("self.{n}"),
            d if d >= 0 => format!("{}.{n}", self.dueno(d as i64)),
            _ => n.into(),
        }
    }
    fn dueno(&self, n: i64) -> String {
        match n {
            -1 => "self".into(),
            -2 => "other".into(),
            -3 => "all".into(),
            -4 => "noone".into(),
            -5 => "global".into(),
            n => nombre(&self.r.objetos, n).map_or_else(|| format!("({n})"), Into::into),
        }
    }
    fn texto(&self, t: &str) -> String {
        if self.r.escapes {
            let mut o = String::from("\"");
            for c in t.chars() {
                match c {
                    '"' => o.push_str("\\\""),
                    '\\' => o.push_str("\\\\"),
                    '\n' => o.push_str("\\n"),
                    '\r' => o.push_str("\\r"),
                    '\t' => o.push_str("\\t"),
                    c if (c as u32) < 32 => _ = write!(o, "\\x{:02x}", c as u32),
                    c => o.push(c),
                }
            }
            return o + "\"";
        }
        // Sin escapes: cada parte entre las comillas que no contiene.
        if !t.contains('"') {
            format!("\"{t}\"")
        } else if !t.contains('\'') {
            format!("'{t}'")
        } else {
            format!("({})", t.split('"').map(|x| format!("\"{x}\"")).collect::<Vec<_>>().join(" + '\"' + "))
        }
    }
    /// Expresión entre paréntesis si la rodea otro operador.
    fn hoja(&mut self, e: &E) -> String {
        let t = self.expr(e);
        match limpio(e) {
            E::Bin(..) | E::Un(..) | E::Junta(..) | E::Si(..) | E::Nulo(..) | E::Asigna(..) | E::Codigo(..) | E::Nuevo(..) => format!("({t})"),
            E::Lit(x) if x.starts_with('-') => format!("({t})"),
            _ => t,
        }
    }
    fn lado(&mut self, e: &E, fuera: &str, izq: bool) -> String {
        fn nivel(o: &str) -> u8 {
            match o { "*" | "/" | "div" | "mod" => 5, "+" | "-" => 4, "==" | "!=" | "<" | "<=" | ">" | ">=" => 3, "&&" | "||" => 2, _ => 0 }
        }
        match limpio(e) {
            E::Bin(o, ..) if { let (d, f) = (nivel(o), nivel(fuera)); d > 0 && f > 0 && (d > f || d == f && izq && f >= 4) } => self.expr(e),
            E::Lit(_) if fuera != "-" => self.expr(e),
            _ => self.hoja(e),
        }
    }
    fn lista_e(&mut self, v: &[E]) -> String {
        v.iter().map(|x| self.expr(x)).collect::<Vec<_>>().join(", ")
    }
    fn clase(&self, f: &str, k: usize) -> Option<&'a [String]> {
        let r = self.r;
        let v = match (f, k) {
            ("instance_create", 2) | ("instance_create_layer" | "instance_create_depth", 3) | ("instance_exists" | "instance_number" | "instance_find" | "instance_change" | "instance_destroy", 0)
            | ("instance_nearest" | "instance_furthest" | "instance_place" | "instance_position" | "place_meeting" | "position_meeting" | "collision_point", 2) | ("collision_circle", 3)
            | ("collision_line" | "collision_rectangle" | "collision_ellipse", 4) | ("object_is_ancestor", _) => &r.objetos,
            (f, 0) if f.starts_with("object_") => &r.objetos,
            (f, 0) if f.starts_with("draw_sprite") || f.starts_with("sprite_") && !f.starts_with("sprite_add") && !f.starts_with("sprite_create") => &r.sprites,
            ("audio_play_sound" | "audio_stop_sound" | "audio_is_playing" | "audio_pause_sound" | "audio_resume_sound" | "audio_sound_gain" | "sound_play" | "sound_loop" | "sound_stop" | "sound_isplaying", 0) => &r.sonidos,
            ("room_goto" | "room_exists" | "room_get_name", 0) => &r.salas,
            ("draw_set_font" | "font_get_name" | "font_exists", 0) => &r.fuentes,
            ("shader_set" | "shader_get_uniform" | "shader_get_sampler_index", 0) => &r.sombreadores,
            ("path_start", 0) => &r.rutas,
            _ => return None,
        };
        Some(v)
    }
    fn con_recurso(&mut self, e: &E, v: Option<&[String]>) -> String {
        match (v, limpio(e)) {
            (Some(v), E::Lit(t)) => t.parse().ok().and_then(|n| nombre(v, n)).map_or_else(|| t.clone(), Into::into),
            _ => self.expr(e),
        }
    }
    fn clase_var(&self, e: &E) -> Option<&'a [String]> {
        let n = match limpio(e) { E::Var(_, n) | E::Campo(_, n) => n, _ => return None };
        match &**n {
            "sprite_index" | "mask_index" => Some(&self.r.sprites),
            "object_index" => Some(&self.r.objetos),
            "room" => Some(&self.r.salas),
            _ => None,
        }
    }
    pub fn expr(&mut self, e: &E) -> String {
        match e {
            E::Lit(t) => t.clone(),
            E::Texto(t) => self.texto(t),
            E::Funcion(f) => funcion(f).into(),
            E::Recurso(n) => match self.r.referencia(*n) { Some(t) => t.into(), None => format!("/* recurso {}:{} */ {}", n >> 24, n & 0xff_ffff, n & 0xff_ffff) },
            E::Dueno(n) => self.dueno(*n),
            E::Var(d, n) => self.var(*d, n),
            E::Campo(o, n) => format!("{}.{n}", self.hoja(o)),
            E::Indice(a, v) => {
                let a = self.hoja(a);
                let v: Vec<String> = v.iter().map(|k| match k { E::Junta(",", v) => self.lista_e(v), k => self.expr(k) }).collect();
                format!("{a}[{}]", v.join("]["))
            }
            E::Llama(f, a) => {
                let v: Vec<String> = match &**f {
                    E::Funcion(f) => a.iter().enumerate().map(|(k, x)| { let c = self.clase(f, k); self.con_recurso(x, c) }).collect(),
                    _ => a.iter().map(|x| self.expr(x)).collect(),
                };
                format!("{}({})", self.hoja(f), v.join(", "))
            }
            E::Bin(o, a, b) => {
                let (ca, cb) = if matches!(*o, "==" | "!=") { (self.clase_var(b), self.clase_var(a)) } else { (None, None) };
                let x = if ca.is_some() && matches!(limpio(a), E::Lit(_)) { self.con_recurso(a, ca) } else { self.lado(a, o, true) };
                let y = if cb.is_some() && matches!(limpio(b), E::Lit(_)) { self.con_recurso(b, cb) } else { self.lado(b, o, false) };
                format!("{x} {o} {y}")
            }
            E::Un(o, a) => format!("{o}{}", self.hoja(a)),
            E::Junta(o, v) => v.iter().map(|x| self.lado(x, o, false)).collect::<Vec<_>>().join(&format!(" {o} ")),
            E::Si(c, a, b) => format!("{} ? {} : {}", self.hoja(c), self.hoja(a), self.hoja(b)),
            E::Nulo(a, b) => format!("{} ?? {}", self.hoja(a), self.hoja(b)),
            E::Codigo(k, c) => self.funcion(*k, "", *c),
            E::Nuevo(f, a) => {
                if let E::Asigna(_, _, c) = &**f && let E::Codigo(k, true) = &**c && let Some(t) = self.estructura(*k, a) {
                    return t;
                }
                format!("new {}({})", self.hoja(f), self.lista_e(a))
            }
            E::Lista(v) => format!("[{}]", self.lista_e(v)),
            E::Dup(_, e) => self.expr(e),
            E::Asigna(l, o, x) => format!("{} {o} {}", self.expr(l), self.expr(x)),
            E::Suma1(l, o, antes) => if *antes { format!("{o}{}", self.expr(l)) } else { format!("{}{o}", self.expr(l)) },
        }
    }
    /// `{a: 1, b: x}`: el compilador lo convierte en una constructora que recibe los valores.
    fn estructura(&mut self, k: usize, a: &[E]) -> Option<String> {
        let s = self.cuerpos.get(&k)?.s.as_ref().ok()?;
        let v = s.iter().map(|s| match s {
            S::Asigna(E::Var(-1, n), "=", x) => {
                let x = pon_argumentos(x, a)?;
                Some((n, x))
            }
            _ => None,
        }).collect::<Option<Vec<_>>>()?;
        let v: Vec<String> = v.into_iter().map(|(n, x)| format!("{}: {}", if es_nombre(n) { n.clone() } else { self.texto(n) }, self.expr(&x))).collect();
        Some(format!("{{{}}}", v.join(", ")))
    }
    fn funcion(&mut self, k: usize, n: &str, constructora: bool) -> String {
        if self.nivel > 20 || !self.escritas.insert(k) {
            return funcion(&self.codigos[k].nombre).into();
        }
        let a: Vec<String> = (0..self.codigos[k].argumentos.min(64)).map(|i| format!("argument{i}")).collect();
        self.nivel += 1;
        let e = std::mem::take(&mut self.estatico);
        let c = self.cuerpo(k, self.hondo + 1);
        self.estatico = e;
        self.nivel -= 1;
        let mut o = format!("function{}{n}({}){} {{\n{c}", if n.is_empty() { "" } else { " " }, a.join(", "), if constructora { " constructor" } else { "" });
        sangra(&mut o, self.hondo);
        o + "}"
    }
    /// Una sentencia sin sangría ni punto y coma, si cabe en una línea.
    fn simple(&mut self, s: &S) -> Option<String> {
        Some(match s {
            S::Expr(e) => self.expr(e),
            S::Asigna(l, o, x) => {
                let c = self.clase_var(l);
                let x = if c.is_some() { self.con_recurso(x, c) } else { self.expr(x) };
                match l {
                    E::Var(-7, n) if *o == "=" && self.declaradas.insert(n.clone()) => format!("var {n} = {x}"),
                    E::Var(-16, n) if *o == "=" && self.estatico => format!("static {n} = {x}"),
                    l => format!("{} {o} {x}", self.expr(l)),
                }
            }
            S::Rompe => "break".into(),
            S::Sigue => "continue".into(),
            S::Devuelve(e) => format!("return {}", self.expr(e)),
            S::Sale => "exit".into(),
            _ => return None,
        })
    }
    fn bloque(&mut self, s: &[S], h: usize, o: &mut String) {
        o.push_str("{\n");
        self.lista(s, h + 1, o);
        sangra(o, h);
        o.push('}');
    }
    fn lista(&mut self, s: &[S], h: usize, o: &mut String) {
        let antes = std::mem::replace(&mut self.hondo, h);
        let mut i = 0;
        while i < s.len() {
            // for: inicio, condición e incremento sobre la misma variable.
            if let (Some(v), S::Asigna(_, "=", _), Some(b)) = (destino(&s[i]), &s[i], s.get(i + 1)) {
                let usa = |c: &E| { let mut hay = false; recorre(c, &mut |e| hay |= e == v); hay };
                let partes = match b {
                    S::Para(c, p, cuerpo) if p.len() == 1 && destino(&p[0]) == Some(v) && usa(c) => Some((c, &p[0], &cuerpo[..])),
                    S::Mientras(c, cuerpo) => cuerpo.split_last().filter(|(p, r)| destino(p) == Some(v) && usa(c) && !tiene_sigue(r)).map(|(p, r)| (c, p, r)),
                    _ => None,
                };
                if let Some((c, p, cuerpo)) = partes && let Some(ini) = self.simple(&s[i]) {
                    sangra(o, h);
                    let c = self.expr(c);
                    let p = self.simple(p).unwrap_or_default();
                    _ = write!(o, "for ({ini}; {c}; {p}) ");
                    self.bloque(cuerpo, h, o);
                    o.push('\n');
                    i += 2;
                    continue;
                }
            }
            sangra(o, h);
            self.una(&s[i], h, o);
            o.push('\n');
            i += 1;
        }
        self.hondo = antes;
    }
    fn una(&mut self, s: &S, h: usize, o: &mut String) {
        // Las funciones con nombre se declaran, no se asignan.
        if let S::Asigna(E::Var(-1 | -16, n), "=", E::Codigo(k, c)) = s && funcion(&self.codigos[*k].nombre) == n && !self.codigos[*k].nombre.contains("anon") && es_nombre(n) {
            let t = self.funcion(*k, n, *c);
            o.push_str(&t);
            return;
        }
        if let Some(t) = self.simple(s) {
            o.push_str(&t);
            o.push(';');
            return;
        }
        match s {
            S::Si(c, a, b) => {
                _ = write!(o, "if ({}) ", self.expr(c));
                self.bloque(a, h, o);
                match &b[..] {
                    [] => {}
                    [x @ S::Si(..)] => {
                        o.push_str(" else ");
                        self.una(x, h, o);
                    }
                    b => {
                        o.push_str(" else ");
                        self.bloque(b, h, o);
                    }
                }
            }
            S::Mientras(c, a) => {
                _ = write!(o, "while ({}) ", self.expr(c));
                self.bloque(a, h, o);
            }
            S::Para(c, p, a) => {
                let c = self.expr(c);
                let t: Vec<String> = p.iter().filter_map(|x| self.simple(x)).collect();
                if t.len() == p.len() {
                    _ = write!(o, "for (; {c}; {}) ", if t.len() == 1 { t[0].clone() } else { format!("{{ {}; }}", t.join("; ")) });
                } else {
                    let mut t = String::new();
                    self.bloque(p, h, &mut t);
                    _ = write!(o, "for (; {c}; {t}) ");
                }
                self.bloque(a, h, o);
            }
            S::Hasta(a, c) => {
                o.push_str("do ");
                self.bloque(a, h, o);
                _ = write!(o, " until ({});", self.expr(c));
            }
            S::Repite(n, a) => {
                _ = write!(o, "repeat ({}) ", self.expr(n));
                self.bloque(a, h, o);
            }
            S::Con(e, a) => {
                let t = match numero(e) { Some(n) => self.dueno(n), None => self.expr(e) };
                _ = write!(o, "with ({}) ", t.trim_start_matches('(').trim_end_matches(if t.starts_with('(') { ")" } else { "\0" }));
                self.bloque(a, h, o);
            }
            S::Segun(e, v) => {
                _ = writeln!(o, "switch ({}) {{", self.expr(e));
                let c = self.clase_var(e);
                for (n, a) in v {
                    for n in n {
                        sangra(o, h + 1);
                        match n {
                            Some(n) => _ = writeln!(o, "case {}:", if c.is_some() { self.con_recurso(n, c) } else { self.expr(n) }),
                            None => o.push_str("default:\n"),
                        }
                    }
                    self.lista(a, h + 2, o);
                }
                sangra(o, h);
                o.push('}');
            }
            S::Prueba(a, e, b, c) => {
                o.push_str("try ");
                self.bloque(a, h, o);
                let n = match e { E::Var(_, n) => { self.declaradas.insert(n.clone()); n.clone() }, e => self.expr(e) };
                _ = write!(o, " catch ({n}) ");
                self.bloque(b, h, o);
                if !c.is_empty() {
                    o.push_str(" finally ");
                    self.bloque(c, h, o);
                }
            }
            S::Estatico(a) => {
                // Cada línea lleva ya su «static».
                let mut t = String::new();
                let e = std::mem::replace(&mut self.estatico, true);
                self.lista(a, h, &mut t);
                self.estatico = e;
                o.push_str(t.trim());
            }
            _ => {}
        }
    }
}
/// La expresión con cada `argument[n]` cambiado por su valor. `None` si queda alguno sin valor conocido.
fn pon_argumentos(e: &E, a: &[E]) -> Option<E> {
    let de = |n: usize| a.get(n).cloned();
    let v = |v: &[E]| v.iter().map(|x| pon_argumentos(x, a)).collect::<Option<Vec<_>>>();
    let c = |x: &E| pon_argumentos(x, a).map(Box::new);
    Some(match e {
        E::Indice(b, i) if matches!(&**b, E::Var(-15, n) if n == "argument") && i.len() == 1 => de(usize::try_from(numero(&i[0])?).ok()?)?,
        E::Var(-15, n) => de(n.strip_prefix("argument")?.parse().ok()?)?,
        E::Lit(_) | E::Texto(_) | E::Funcion(_) | E::Recurso(_) | E::Dueno(_) | E::Var(..) | E::Codigo(..) => e.clone(),
        E::Campo(x, n) => E::Campo(c(x)?, n.clone()),
        E::Indice(x, i) => E::Indice(c(x)?, v(i)?),
        E::Llama(f, x) => E::Llama(c(f)?, v(x)?),
        E::Bin(o, x, y) => E::Bin(o, c(x)?, c(y)?),
        E::Un(o, x) => E::Un(o, c(x)?),
        E::Junta(o, x) => E::Junta(o, v(x)?),
        E::Si(x, y, z) => E::Si(c(x)?, c(y)?, c(z)?),
        E::Nulo(x, y) => E::Nulo(c(x)?, c(y)?),
        // Una estructura dentro de otra: su constructora no usa estos argumentos.
        E::Nuevo(f, x) => E::Nuevo(f.clone(), v(x)?),
        E::Lista(x) => E::Lista(v(x)?),
        E::Dup(k, x) => E::Dup(*k, c(x)?),
        E::Asigna(..) | E::Suma1(..) => return None,
    })
}
/// Recorre todas las expresiones de unas sentencias.
fn mira(s: &[S], f: &mut dyn FnMut(&E)) {
    for x in s {
        match x {
            S::Expr(a) | S::Devuelve(a) => recorre(a, f),
            S::Asigna(a, _, b) => {
                recorre(a, f);
                recorre(b, f);
            }
            S::Si(c, a, b) => {
                recorre(c, f);
                mira(a, f);
                mira(b, f);
            }
            S::Mientras(c, a) | S::Hasta(a, c) | S::Repite(c, a) | S::Con(c, a) => {
                recorre(c, f);
                mira(a, f);
            }
            S::Para(c, a, b) => {
                recorre(c, f);
                mira(a, f);
                mira(b, f);
            }
            S::Segun(c, v) => {
                recorre(c, f);
                for (n, a) in v {
                    n.iter().flatten().for_each(|e| recorre(e, f));
                    mira(a, f);
                }
            }
            S::Prueba(a, e, b, c) => {
                mira(a, f);
                recorre(e, f);
                mira(b, f);
                mira(c, f);
            }
            S::Estatico(a) => mira(a, f),
            S::Rompe | S::Sigue | S::Sale => {}
        }
    }
}
