//! Guiones de Ren'Py (.rpyc) a su fuente (.rpy). Cada nodo guarda la línea en la que estaba, así que
//! las sentencias vuelven a su sitio; los comentarios no se guardan.
use super::pickle::{Id, Pickle, Val};
use crate::util::*;

pub fn es(b: &[u8]) -> bool {
    b.starts_with(b"RENPY RPC2")
}
/// Datos serializados: la primera sección (el guion tal como se escribió).
fn datos(b: &[u8]) -> Res<Vec<u8>> {
    if !es(b) {
        // Antes de la versión 6.18 el archivo entero es una sola sección.
        return if b.first() == Some(&0x78) { zlib_max(b) } else { Err("no es un guion de Ren'Py, o su formato fue modificado: no se abre".into()) };
    }
    let mut l = Lector::nuevo(b, false);
    l.i = 10;
    loop {
        let (n, i, t) = (l.u32()?, l.u32()? as usize, l.u32()? as usize);
        match n {
            0 => return Err("guion sin contenido".into()),
            1 => return zlib_max(tramo(b, i, t)?),
            _ => {}
        }
    }
}
fn zlib_max(b: &[u8]) -> Res<Vec<u8>> {
    leer_max(flate2::read::ZlibDecoder::new(b), 256 << 20)
}
pub struct Fuente {
    pub texto: String,
    pub notas: Vec<String>,
}
pub fn fuente(b: &[u8]) -> Res<Fuente> {
    let p = Pickle::leer(&datos(b)?)?;
    let stmts = match p.lista(p.raiz) {
        [_, s] => *s,
        _ => return Err("guion con una estructura inesperada".into()),
    };
    let mut e = Escritor { p: &p, s: String::new(), linea: 0, sangria: 0, notas: vec![], pasos: 0, init: false, tras_repetido: String::new(), desfase: 0 };
    e.bloque(stmts)?;
    e.s.push('\n');
    // Los nombres que empiezan por `__` llevan delante el del archivo: Ren'Py lo vuelve a poner al leerlos.
    if let Some(f) = p.lista(stmts).iter().find_map(|x| p.dato_texto(*x, "filename")) {
        e.s = e.s.replace(&prefijo(f), "__");
    }
    Ok(Fuente { texto: e.s, notas: e.notas })
}
struct Escritor<'a> {
    p: &'a Pickle,
    s: String,
    /// Última línea escrita.
    linea: usize,
    sangria: usize,
    notas: Vec<String>,
    pasos: usize,
    /// Dentro de un bloque `init`.
    init: bool,
    /// Idioma del grupo `translate … strings` abierto.
    tras_repetido: String,
    /// Valor vigente de `init offset`, que se suma a todas las prioridades.
    desfase: i64,
}
/// Prioridad de las sentencias que se ejecutan al iniciar sin decir `init`.
fn normal(c: &str) -> Option<i64> {
    Some(match c {
        "Image" | "Testcase" => 500,
        "Screen" => -500,
        "Define" | "Default" | "Transform" | "Style" | "TranslateString" => 0,
        _ => return None,
    })
}
fn prefijo(archivo: &str) -> String {
    let f = archivo.rsplit(['/', '\\']).next().unwrap_or(archivo);
    let f = f.rsplit_once('.').map_or(f, |x| x.0).replace(' ', "_");
    let f: String = f.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c.to_string() } else { format!("0x{:x}", c as u32) }).collect();
    format!("_m1_{f}__")
}
/// Nombre de la clase sin su módulo.
fn corta(c: &str) -> &str {
    c.rsplit('.').next().unwrap_or(c)
}
pub fn cita(t: &str) -> String {
    let mut s = String::from("\"");
    let mut previo = ' ';
    for (k, c) in t.chars().enumerate() {
        match c {
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '"' => s.push_str("\\\""),
            // Ren'Py junta los espacios seguidos.
            ' ' if previo == ' ' && k > 0 => s.push_str("\\ "),
            _ => s.push(c),
        }
        previo = c;
    }
    s.push('"');
    s
}
impl<'a> Escritor<'a> {
    fn gasta(&mut self) -> Res<()> {
        self.pasos += 1;
        // Un archivo hostil puede citar muchas veces el mismo nodo y crecer sin medida.
        if self.pasos > 4_000_000 || self.s.len() > 128 << 20 {
            return Err("guion con demasiados nodos".into());
        }
        if self.sangria > 200 {
            return Err("guion demasiado anidado".into());
        }
        Ok(())
    }
    /// Escribe una línea en su posición original o, si ya se pasó, en la siguiente.
    fn emite(&mut self, linea: usize, t: &str) {
        let salto = if self.linea == 0 { linea.max(1) - 1 } else { linea.saturating_sub(self.linea).max(1) };
        self.s.extend(std::iter::repeat_n('\n', salto.min(100_000)));
        self.linea = if self.linea == 0 { linea.max(1) } else { linea.max(self.linea + 1) };
        self.s.extend(std::iter::repeat_n("    ", self.sangria));
        self.s.push_str(t);
        self.linea += t.matches('\n').count();
    }
    fn pega(&mut self, t: &str) {
        self.s.push_str(t);
        self.linea += t.matches('\n').count();
    }
    fn nota(&mut self, linea: usize, t: String) {
        if self.notas.len() < 50 {
            self.notas.push(format!("línea {linea}: {t}"));
        }
        self.emite(linea, &format!("# [Leviathan] {t}"));
    }
    fn dentro(&mut self, f: impl FnOnce(&mut Self) -> Res<()>) -> Res<()> {
        self.sangria += 1;
        let r = f(self);
        self.sangria -= 1;
        r
    }
    fn linea_de(&self, i: Id) -> usize {
        let n = self.p.dato(i, "linenumber").or_else(|| {
            let l = self.p.dato(i, "location").or(self.p.dato(i, "loc"))?;
            self.p.lista(l).get(1).copied()
        });
        n.and_then(|n| self.p.entero(n)).and_then(|n| usize::try_from(n).ok()).unwrap_or(0)
    }
    /// Texto de una expresión: directa o dentro de un PyCode.
    fn expr(&self, i: Id) -> String {
        if corta(self.p.clase(i)) == "PyCode" {
            return self.codigo(i);
        }
        self.p.texto(i).unwrap_or_default().trim().to_string()
    }
    fn codigo(&self, i: Id) -> String {
        let Val::Objeto { estado: Some(e), .. } = &self.p.v[i] else { return String::new() };
        self.p.lista(*e).get(1).and_then(|s| self.p.texto(*s)).unwrap_or_default().to_string()
    }
    fn campo_expr(&self, i: Id, n: &str) -> Option<String> {
        self.p.dato(i, n).map(|x| self.expr(x))
    }
    fn palabras(&self, i: Id) -> String {
        self.p.lista(i).iter().map(|x| self.expr(*x)).collect::<Vec<_>>().join(" ")
    }
    fn comas(&self, i: Id) -> String {
        self.p.lista(i).iter().map(|x| self.expr(*x)).collect::<Vec<_>>().join(", ")
    }

    // ---------------------------------------------------------------- parámetros y argumentos

    fn parametros(&self, i: Option<Id>) -> String {
        let Some(i) = i else { return String::new() };
        let p = self.p;
        let mut v: Vec<String> = vec![];
        let uno = |n: String, d: Option<Id>| match d.filter(|d| !p.nada(*d)) {
            Some(d) => format!("{n}={}", self.expr(d)),
            None => n,
        };
        let Some(ps) = p.dato(i, "parameters") else { return String::new() };
        if !p.mapa(ps).is_empty() || p.campo(i, "positional").is_none() {
            // Ren'Py 8.2 y posteriores: cada parámetro lleva su clase (0 a 4, como en `inspect`).
            let mut barra = false;
            let mut estrella = false;
            for (_, x) in p.mapa(ps) {
                let n = p.dato_texto(*x, "name").unwrap_or("?").to_string();
                let k = p.dato(*x, "kind").and_then(|k| p.entero(k)).unwrap_or(1);
                if barra && k != 0 {
                    v.push("/".into());
                }
                barra = k == 0;
                if k == 3 && !estrella {
                    v.push("*".into());
                }
                estrella |= k >= 2;
                v.push(match k {
                    2 => format!("*{n}"),
                    4 => format!("**{n}"),
                    _ => uno(n, p.campo(*x, "default")),
                });
            }
            if barra {
                v.push("/".into());
            }
        } else {
            let nombre = |n: &str| p.dato(i, n).map(|l| p.lista(l).iter().filter_map(|x| p.lista(*x).first().and_then(|x| p.texto(*x))).collect::<Vec<_>>()).unwrap_or_default();
            let (solo, clave) = (nombre("positional_only"), nombre("keyword_only"));
            let extra = p.dato_texto(i, "extrapos");
            let posicionales: Vec<&str> = p.dato(i, "positional").map(|l| p.lista(l).iter().filter_map(|x| p.texto(*x).or(p.lista(*x).first().and_then(|x| p.texto(*x)))).collect()).unwrap_or_default();
            let mut puesto = false;
            for x in p.lista(ps) {
                let [n, d] = p.lista(*x) else { continue };
                let n = p.texto(*n).unwrap_or("?");
                // Antes de la 8.2 lo que iba tras el asterisco solo se nota en que falta en `positional`.
                if !puesto && (clave.first() == Some(&n) || extra.is_some() && !posicionales.contains(&n)) {
                    v.push(format!("*{}", extra.unwrap_or("")));
                    puesto = true;
                }
                v.push(uno(n.into(), Some(*d)));
                if solo.last() == Some(&n) {
                    v.push("/".into());
                }
            }
            if let Some(e) = extra && !puesto {
                v.push(format!("*{e}"));
            }
            if let Some(e) = p.dato_texto(i, "extrakw") {
                v.push(format!("**{e}"));
            }
        }
        format!("({})", v.join(", "))
    }
    fn argumentos(&self, i: Option<Id>) -> String {
        let Some(i) = i else { return String::new() };
        let p = self.p;
        let indices = |n: &str| p.dato(i, n).map(|s| p.lista(s).iter().filter_map(|x| p.entero(*x)).collect::<Vec<_>>()).unwrap_or_default();
        let (uno, dos) = (indices("starred_indexes"), indices("doublestarred_indexes"));
        let mut v: Vec<String> = vec![];
        for (k, a) in p.dato(i, "arguments").map(|a| p.lista(a)).unwrap_or_default().iter().enumerate() {
            let [n, x] = p.lista(*a) else { continue };
            let x = self.expr(*x);
            v.push(match p.texto(*n) {
                _ if uno.contains(&(k as i64)) => format!("*{x}"),
                _ if dos.contains(&(k as i64)) => format!("**{x}"),
                Some(n) => format!("{n}={x}"),
                None => x,
            });
        }
        for (n, m) in [("extrapos", "*"), ("extrakw", "**")] {
            if let Some(x) = self.campo_expr(i, n) {
                v.push(format!("{m}{x}"));
            }
        }
        format!("({})", v.join(", "))
    }

    // ---------------------------------------------------------------- sentencias

    fn bloque(&mut self, i: Id) -> Res<()> {
        let mut v = self.p.lista(i);
        // Ren'Py añade un `return` al final de cada guion, en la línea de la última sentencia.
        if let [.., a, b] = v && self.sangria == 0 && corta(self.p.clase(*b)) == "Return" && self.p.dato(*b, "expression").is_none() && self.linea_de(*a) == self.linea_de(*b) {
            v = &v[..v.len() - 1];
        }
        let mut k = 0;
        while k < v.len() {
            // Si varias seguidas comparten una diferencia con su prioridad normal, había un `init offset`.
            if let Some(d) = self.diferencia(v[k]) && d != self.desfase && self.linea + 1 < self.linea_de(v[k]) {
                let sig: Vec<_> = v[k + 1..].iter().filter_map(|x| self.diferencia(*x)).take(2).collect();
                if sig == [d, d] || d == 0 {
                    self.emite(self.linea_de(v[k]) - 1, &format!("init offset = {d}"));
                    self.desfase = d;
                }
            }
            k += self.sentencia(&v[k..])?.max(1);
        }
        Ok(())
    }
    fn prioridad(&self, i: Id) -> i64 {
        self.p.dato(i, "priority").and_then(|x| self.p.entero(x)).unwrap_or(0)
    }
    /// Diferencia entre la prioridad de un `init` implícito y la que tendría por su clase.
    fn diferencia(&self, i: Id) -> Option<i64> {
        if corta(self.p.clase(i)) != "Init" {
            return None;
        }
        let x = *self.p.lista(self.p.dato(i, "block")?).first()?;
        let n = normal(corta(self.p.clase(x)))?;
        Some(self.prioridad(i).saturating_sub(n))
    }
    /// Bloque sangrado, con `pass` si está vacío.
    fn cuerpo(&mut self, i: Option<Id>) -> Res<()> {
        self.dentro(|e| {
            let n = e.s.len();
            if let Some(i) = i {
                e.bloque(i)?;
            }
            if e.s.len() == n {
                e.emite(0, "pass");
            }
            Ok(())
        })
    }
    fn python(&mut self, l: usize, cab: &str, codigo: &str) {
        self.emite(l, &format!("{cab}:"));
        self.sangria += 1;
        // La primera línea del código es la de la propia cabecera.
        let mut dentro = Python::default();
        for (k, t) in codigo.split('\n').enumerate() {
            let libre = dentro.libre();
            dentro.linea(t);
            if t.trim().is_empty() && libre {
                continue;
            }
            if libre {
                self.emite(l + k, t);
            } else {
                // Dentro de un texto o de paréntesis la línea va tal cual.
                self.pega("\n");
                self.pega(t);
            }
        }
        self.sangria -= 1;
    }
    fn almacen(&self, i: Id) -> String {
        let s = self.p.dato_texto(i, "store").unwrap_or("store");
        s.strip_prefix("store.").map(|s| format!("{s}.")).unwrap_or_default()
    }
    /// Escribe la primera sentencia de `v` y dice cuántas ha gastado.
    fn sentencia(&mut self, v: &[Id]) -> Res<usize> {
        self.gasta()?;
        let p = self.p;
        let i = v[0];
        let l = self.linea_de(i);
        let clase = |k: usize| v.get(k).map(|i| corta(p.clase(*i))).unwrap_or("");
        let misma = |e: &Self, k: usize| v.get(k).is_some_and(|x| e.linea_de(*x) == l);
        match clase(0) {
            "Say" | "TranslateSay" => {
                if clase(0) == "TranslateSay" && let Some(len) = p.dato_texto(i, "language") {
                    self.emite(l.saturating_sub(1), &format!("translate {len} {}:", p.dato_texto(i, "identifier").unwrap_or("?")));
                    return self.dentro(|e| { e.dice(i, l); Ok(()) }).map(|_| 1);
                }
                // El texto que precede a las opciones de un menú va dentro de él.
                if clase(1) == "Menu" && p.campo(i, "interact").is_some_and(|x| !p.si(x)) && self.linea_de(v[1]) < l {
                    self.menu(v[1], None, Some(i))?;
                    return Ok(2);
                }
                self.dice(i, l);
            }
            "Init" => self.inicio(i, l)?,
            "Label" => {
                let n = p.dato_texto(i, "name").or(p.dato_texto(i, "_name")).unwrap_or("?").to_string();
                let vacia = p.dato(i, "block").is_none_or(|b| p.lista(b).is_empty());
                if vacia && p.dato(i, "parameters").is_none() {
                    if clase(1) == "Menu" && misma(self, 1) {
                        self.menu(v[1], Some(&n), None)?;
                        return Ok(2);
                    }
                    if clase(1) == "Say" && clase(2) == "Menu" && misma(self, 2) {
                        self.menu(v[2], Some(&n), Some(v[1]))?;
                        return Ok(3);
                    }
                }
                let h = if p.campo(i, "hide").is_some_and(|x| p.si(x)) { " hide" } else { "" };
                // `init label` admite dentro sentencias de inicio sin envolver.
                let de_inicio = !self.init && p.dato(i, "block").is_some_and(|b| p.lista(b).iter().any(|x| normal(corta(p.clase(*x))).is_some()));
                self.emite(l, &format!("{}label {n}{}{h}:", if de_inicio { "init " } else { "" }, self.parametros(p.dato(i, "parameters"))));
                if !vacia {
                    let antes = self.init;
                    self.init |= de_inicio;
                    let r = self.cuerpo(p.dato(i, "block"));
                    self.init = antes;
                    r?;
                }
            }
            "Python" | "EarlyPython" => self.bloque_python(i, l, "", clase(0) == "EarlyPython"),
            "Image" => {
                let n = p.dato(i, "imgname").map(|n| self.palabras(n)).unwrap_or_default();
                match p.dato(i, "code") {
                    Some(c) => self.emite(l, &format!("image {n} = {}", self.expr(c))),
                    None => {
                        self.emite(l, &format!("image {n}:"));
                        self.atl(p.dato(i, "atl"))?;
                    }
                }
            }
            "Transform" => {
                self.emite(l, &format!("transform {}{}{}:", self.almacen(i), p.dato_texto(i, "varname").unwrap_or("?"), self.parametros_o_nada(p.dato(i, "parameters"))));
                self.atl(p.dato(i, "atl"))?;
            }
            "Define" | "Default" => {
                let ind = self.campo_expr(i, "index").map(|x| format!("[{x}]")).unwrap_or_default();
                let op = p.dato_texto(i, "operator").unwrap_or("=");
                let t = format!("{} {}{}{ind} {op} {}", clase(0).to_lowercase(), self.almacen(i), p.dato_texto(i, "varname").unwrap_or("?"), self.campo_expr(i, "code").unwrap_or_default());
                self.emite(l, &t);
            }
            "Show" | "Scene" | "Hide" | "ShowLayer" | "Camera" => {
                self.muestra(i, l, "")?;
            }
            "With" => {
                let e = self.campo_expr(i, "expr").unwrap_or_default();
                // `show … with X` se guarda como tres sentencias.
                if p.dato(i, "paired").is_some() && clase(2) == "With" && matches!(clase(1), "Show" | "Scene" | "Hide") {
                    let w = self.campo_expr(v[2], "expr").unwrap_or_default();
                    self.muestra(v[1], l, &format!(" with {w}"))?;
                    return Ok(3);
                }
                self.emite(l, &format!("with {e}"));
            }
            "Call" => {
                let mut t = self.salto(i, "call", "label");
                let a = self.argumentos(p.dato(i, "arguments"));
                if !a.is_empty() {
                    t += if p.campo(i, "expression").is_some_and(|x| p.si(x)) { " pass " } else { "" };
                    t += &a;
                }
                let mut n = 1;
                if clase(1) == "Label" && misma(self, 1) {
                    t += &format!(" from {}", p.dato_texto(v[1], "name").or(p.dato_texto(v[1], "_name")).unwrap_or("?"));
                    n = 2;
                }
                if v.get(n).is_some_and(|x| corta(p.clase(*x)) == "Pass") && misma(self, n) {
                    n += 1;
                }
                self.emite(l, &t);
                return Ok(n);
            }
            "Jump" => {
                let t = self.salto(i, "jump", "target");
                self.emite(l, &t);
            }
            "Return" => {
                let t = self.campo_expr(i, "expression").map(|e| format!(" {e}")).unwrap_or_default();
                self.emite(l, &format!("return{t}"));
            }
            "Pass" => self.emite(l, "pass"),
            "Menu" => self.menu(i, None, None)?,
            "While" => {
                self.emite(l, &format!("while {}:", self.campo_expr(i, "condition").unwrap_or_default()));
                self.cuerpo(p.dato(i, "block"))?;
            }
            "If" => {
                let e = p.dato(i, "entries").map(|e| p.lista(e)).unwrap_or_default();
                for (k, x) in e.iter().enumerate() {
                    let [c, b] = p.lista(*x) else { continue };
                    // El `else` se guarda como la condición "True", sin ser una expresión.
                    let otro = k > 0 && k + 1 == e.len() && matches!(&p.v[*c], Val::Texto(t) if t == "True");
                    let linea = if k == 0 { l } else { self.antes_de(*b, *c) };
                    let t = if otro { "else:".into() } else { format!("{} {}:", if k == 0 { "if" } else { "elif" }, self.expr(*c)) };
                    self.emite(linea, &t);
                    self.cuerpo(Some(*b))?;
                }
            }
            "UserStatement" => {
                self.emite(l, p.dato_texto(i, "line").unwrap_or("?"));
                if let Some(b) = p.dato(i, "block") {
                    self.crudo(b)?;
                }
            }
            "PostUserStatement" | "EndTranslate" => {}
            "Translate" => match p.dato_texto(i, "language") {
                // Las marcas de traducción las añade Ren'Py: no estaban en el guion.
                None => {
                    if let Some(b) = p.dato(i, "block") {
                        self.bloque(b)?;
                    }
                }
                Some(len) => {
                    self.emite(l, &format!("translate {len} {}:", p.dato_texto(i, "identifier").unwrap_or("?")));
                    self.cuerpo(p.dato(i, "block"))?;
                }
            },
            "TranslateString" => {
                let len = p.dato_texto(i, "language").unwrap_or("None").to_string();
                if self.tras_repetido != len {
                    self.emite(0, &format!("translate {len} strings:"));
                    self.tras_repetido = len;
                }
                self.sangria += 1;
                let nl = p.dato(i, "newloc").and_then(|x| p.lista(x).get(1).copied()).and_then(|x| p.entero(x)).unwrap_or(0) as usize;
                self.emite(l, &format!("old {}", texto_python(p.dato_texto(i, "old").unwrap_or_default())));
                self.emite(nl, &format!("new {}", texto_python(p.dato_texto(i, "new").unwrap_or_default())));
                self.sangria -= 1;
            }
            "TranslateBlock" | "TranslateEarlyBlock" => {
                let len = p.dato_texto(i, "language").unwrap_or("None").to_string();
                let b = p.dato(i, "block").map(|b| p.lista(b)).unwrap_or_default();
                for x in b {
                    let t = format!("translate {len} ");
                    match corta(p.clase(*x)) {
                        "Style" => self.estilo(*x, l, &t),
                        "Python" | "EarlyPython" => self.bloque_python(*x, l, &t, corta(p.clase(*x)) == "EarlyPython"),
                        n => self.nota(l, format!("traducción con un nodo {n} sin conversión")),
                    }
                }
            }
            "TranslatePython" => {
                let c = p.dato(i, "code").map(|c| self.codigo(c)).unwrap_or_default();
                self.python(l, &format!("translate {} python", p.dato_texto(i, "language").unwrap_or("None")), &c);
            }
            "Style" => self.estilo(i, l, ""),
            "Screen" => {
                if let Some(s) = p.dato(i, "screen") {
                    self.pantalla(s, l)?;
                }
            }
            "RPY" => {
                let r = p.dato(i, "rest").map(|r| p.texto(r).map(str::to_string).unwrap_or_else(|| self.palabras(r))).unwrap_or_default();
                self.emite(l, &format!("rpy {r}"));
            }
            n => {
                let n = n.to_string();
                self.nota(l, format!("nodo {n} sin conversión"));
            }
        }
        Ok(1)
    }
    fn salto(&self, i: Id, orden: &str, campo: &str) -> String {
        let e = if self.p.campo(i, "expression").is_some_and(|x| self.p.si(x)) { "expression " } else { "" };
        format!("{orden} {e}{}", self.campo_expr(i, campo).unwrap_or_default())
    }
    /// Línea probable de la cabecera de un bloque.
    fn antes_de(&self, b: Id, c: Id) -> usize {
        // La condición sabe su línea; el `else`, no: va justo antes de su bloque.
        self.p.campo(c, "linenumber").and_then(|n| self.p.entero(n)).map(|n| n as usize).or_else(|| self.p.lista(c).get(2).and_then(|n| self.p.entero(*n)).map(|n| n as usize)).unwrap_or_else(|| self.p.lista(b).first().map(|x| self.linea_de(*x).saturating_sub(1)).unwrap_or(0))
    }
    fn parametros_o_nada(&self, i: Option<Id>) -> String {
        let t = self.parametros(i);
        if t == "()" { String::new() } else { t }
    }
    fn dice(&mut self, i: Id, l: usize) {
        let p = self.p;
        let mut v: Vec<String> = vec![];
        v.extend(self.campo_expr(i, "who"));
        v.extend(p.dato(i, "attributes").map(|a| self.palabras(a)));
        if let Some(a) = p.dato(i, "temporary_attributes") {
            v.push("@".into());
            v.push(self.palabras(a));
        }
        v.push(cita(p.dato_texto(i, "what").unwrap_or_default()));
        if p.campo(i, "interact").is_some_and(|x| !p.si(x)) {
            v.push("nointeract".into());
        }
        if p.campo(i, "explicit_identifier").is_none_or(|x| p.si(x)) {
            v.extend(p.dato_texto(i, "identifier").map(|t| format!("id {t}")));
        }
        let a = self.argumentos(p.dato(i, "arguments"));
        if !a.is_empty() {
            v.push(a);
        }
        v.extend(self.campo_expr(i, "with_").map(|w| format!("with {w}")));
        v.retain(|t| !t.is_empty());
        self.emite(l, &v.join(" "));
    }
    fn inicio(&mut self, i: Id, l: usize) -> Res<()> {
        let p = self.p;
        let b = p.dato(i, "block").map(|b| p.lista(b)).unwrap_or_default();
        let pri = self.prioridad(i).saturating_sub(self.desfase);
        let num = |n: i64| if n == 0 { "init".to_string() } else { format!("init {n}") };
        let antes = std::mem::replace(&mut self.init, true);
        let mut n = 1;
        if let Some(x) = b.first() {
            let c = corta(p.clase(*x));
            let normal = normal(c).unwrap_or(0);
            let sola = b.len() == 1 && self.linea_de(*x) == l;
            if c == "TranslateString" {
                self.tras_repetido.clear();
                let len = p.dato_texto(*x, "language").unwrap_or("None").to_string();
                self.emite(l, &format!("translate {len} strings:"));
                self.tras_repetido = len;
                self.bloque(p.dato(i, "block").unwrap_or(0))?;
                self.tras_repetido.clear();
                self.init = antes;
                return Ok(());
            }
            if sola && !matches!(c, "Init" | "Say") {
                if matches!(c, "Python" | "Label") || pri != normal {
                    let t = num(pri) + " ";
                    // La cabecera se antepone a la línea que escribe la sentencia.
                    let hueco = self.s.len();
                    self.sentencia(b)?;
                    let ini = self.s[hueco..].find(|c: char| c != '\n' && c != ' ').map(|k| hueco + k).unwrap_or(hueco);
                    self.s.insert_str(ini, &t);
                } else {
                    self.sentencia(b)?;
                }
                n = 0;
            }
        }
        if n == 1 {
            self.emite(l, &format!("{}:", num(pri)));
            self.cuerpo(p.dato(i, "block"))?;
        }
        self.init = antes;
        Ok(())
    }
    fn bloque_python(&mut self, i: Id, l: usize, antes: &str, pronto: bool) {
        let p = self.p;
        let c = p.dato(i, "code").map(|c| self.codigo(c)).unwrap_or_default();
        let oculto = p.campo(i, "hide").is_some_and(|x| p.si(x));
        let a = self.almacen(i);
        if !c.starts_with('\n') && antes.is_empty() && !pronto && !oculto && a.is_empty() {
            self.emite(l, &format!("$ {c}"));
            return;
        }
        let mut t = format!("{antes}python");
        t += if pronto { " early" } else { "" };
        t += if oculto { " hide" } else { "" };
        if !a.is_empty() {
            t += &format!(" in {}", a.trim_end_matches('.'));
        }
        self.python(l, &t, &c);
    }
    fn muestra(&mut self, i: Id, l: usize, con: &str) -> Res<()> {
        let p = self.p;
        let c = corta(p.clase(i));
        let mut t = match c {
            "ShowLayer" => format!("show layer {}", p.dato_texto(i, "layer").unwrap_or("master")),
            "Camera" => format!("camera {}", p.dato_texto(i, "layer").unwrap_or("master")),
            _ => c.to_lowercase(),
        };
        if let Some(a) = p.dato(i, "at_list").filter(|a| !p.lista(*a).is_empty()) {
            t += &format!(" at {}", self.comas(a));
        }
        if matches!(c, "Show" | "Scene" | "Hide") {
            match p.dato(i, "imspec").map(|x| p.lista(x)) {
                None => t += &p.dato_texto(i, "layer").filter(|l| *l != "master").map(|l| format!(" onlayer {l}")).unwrap_or_default(),
                Some(m) => {
                    // Tres campos en las versiones antiguas, seis después y siete desde la 6.13.
                    let m: Vec<Option<Id>> = match m {
                        [n, at, capa] => vec![Some(*n), None, None, Some(*at), Some(*capa), None, None],
                        [n, e, tag, at, capa, z] => vec![Some(*n), Some(*e), Some(*tag), Some(*at), Some(*capa), Some(*z), None],
                        m => m.iter().copied().map(Some).collect(),
                    };
                    let g = |k: usize| m.get(k).copied().flatten().filter(|x| !p.nada(*x));
                    match g(1) {
                        Some(e) => t += &format!(" expression {}", self.expr(e)),
                        None => t += &format!(" {}", g(0).map(|n| self.palabras(n)).unwrap_or_default()),
                    }
                    if let Some(x) = g(2) {
                        t += &format!(" as {}", self.expr(x));
                    }
                    if let Some(x) = g(6).filter(|x| !p.lista(*x).is_empty()) {
                        t += &format!(" behind {}", self.comas(x));
                    }
                    if let Some(x) = g(3).filter(|x| !p.lista(*x).is_empty()) {
                        t += &format!(" at {}", self.comas(x));
                    }
                    if let Some(x) = g(4) {
                        t += &format!(" onlayer {}", self.expr(x));
                    }
                    if let Some(x) = g(5) {
                        t += &format!(" zorder {}", self.expr(x));
                    }
                }
            }
        }
        t += con;
        match p.dato(i, "atl") {
            Some(a) => {
                self.emite(l, &format!("{t}:"));
                self.atl(Some(a))
            }
            None => {
                self.emite(l, &t);
                Ok(())
            }
        }
    }
    fn menu(&mut self, i: Id, nombre: Option<&str>, dice: Option<Id>) -> Res<()> {
        let p = self.p;
        let l = self.linea_de(i);
        let n = nombre.map(|n| format!(" {n}")).unwrap_or_default();
        self.emite(l, &format!("menu{n}{}:", self.argumentos(p.dato(i, "arguments"))));
        self.dentro(|e| {
            if let Some(w) = e.campo_expr(i, "with_") {
                e.emite(0, &format!("with {w}"));
            }
            if let Some(w) = e.campo_expr(i, "set") {
                e.emite(0, &format!("set {w}"));
            }
            if let Some(d) = dice {
                // Dentro del menú nunca espera: no hace falta decirlo.
                let ld = e.linea_de(d);
                let hueco = e.s.len();
                e.dice(d, ld);
                if let Some(k) = e.s[hueco..].rfind(" nointeract") {
                    e.s.replace_range(hueco + k..hueco + k + 11, "");
                }
            }
            let args = p.dato(i, "item_arguments").map(|a| p.lista(a)).unwrap_or_default();
            for (k, x) in p.dato(i, "items").map(|x| p.lista(x)).unwrap_or_default().iter().enumerate() {
                e.gasta()?;
                let [t, c, b] = p.lista(*x) else { continue };
                let t = cita(p.texto(*t).unwrap_or_default());
                if p.nada(*b) {
                    e.emite(0, &t);
                    continue;
                }
                let a = e.argumentos(args.get(k).copied().filter(|a| !p.nada(*a)));
                let a = if a.is_empty() { a } else { format!(" {a}") };
                let si = match e.expr(*c) {
                    c if c == "True" || c.is_empty() => String::new(),
                    c => format!(" if {c}"),
                };
                let ln = p.lista(*b).first().map(|x| e.linea_de(*x).saturating_sub(1)).unwrap_or(0);
                e.emite(ln, &format!("{t}{a}{si}:"));
                e.cuerpo(Some(*b))?;
            }
            Ok(())
        })
    }
    /// Bloque de una sentencia propia del juego: líneas de texto con sus sublíneas.
    fn crudo(&mut self, b: Id) -> Res<()> {
        self.dentro(|e| {
            for x in e.p.lista(b) {
                e.gasta()?;
                let p = e.p;
                let (n, t, h) = match p.lista(*x) {
                    [_, n, t, h] => (*n, *t, *h),
                    // Desde la 8.4 lleva también la sangría.
                    [_, n, _, t, h] => (*n, *t, *h),
                    _ => match &p.v[*x] {
                        Val::Objeto { args, .. } if args.len() >= 4 => (args[1], args[args.len() - 2], args[args.len() - 1]),
                        _ => {
                            e.nota(0, "línea de un bloque propio sin conversión".into());
                            continue;
                        }
                    },
                };
                e.emite(p.entero(n).unwrap_or(0) as usize, p.texto(t).unwrap_or_default());
                e.crudo(h)?;
            }
            Ok(())
        })
    }
    fn estilo(&mut self, i: Id, l: usize, antes: &str) {
        let p = self.p;
        let mut cab = format!("{antes}style {}", p.dato_texto(i, "style_name").unwrap_or("?"));
        if let Some(x) = p.dato_texto(i, "parent") {
            cab += &format!(" is {x}");
        }
        let mut v: Vec<(usize, String)> = vec![];
        if p.campo(i, "clear").is_some_and(|x| p.si(x)) {
            v.push((0, "clear".into()));
        }
        if let Some(x) = p.dato_texto(i, "take") {
            v.push((0, format!("take {x}")));
        }
        for x in p.dato(i, "delattr").map(|x| p.lista(x)).unwrap_or_default() {
            v.push((0, format!("del {}", self.expr(*x))));
        }
        if let Some(x) = p.dato(i, "variant") {
            v.push((self.linea_expr(x), format!("variant {}", self.expr(x))));
        }
        for (k, x) in p.dato(i, "properties").map(|x| p.mapa(x)).unwrap_or_default() {
            v.push((self.linea_expr(*x), format!("{} {}", self.expr(*k), self.expr(*x))));
        }
        self.clausulas(l, &cab, v);
    }
    /// Línea de una expresión, si la guarda.
    fn linea_expr(&self, i: Id) -> usize {
        match &self.p.v[i] {
            Val::Objeto { args, .. } => args.get(2).and_then(|n| self.p.entero(*n)).unwrap_or(0).max(0) as usize,
            _ => 0,
        }
    }
    /// Cabecera con sus cláusulas: en la misma línea o debajo, según su posición.
    fn clausulas(&mut self, l: usize, cab: &str, mut v: Vec<(usize, String)>) {
        v.sort_by_key(|x| x.0);
        let (aqui, abajo): (Vec<_>, Vec<_>) = v.into_iter().partition(|x| x.0 <= l);
        let mut t = cab.to_string();
        for (_, x) in &aqui {
            t += " ";
            t += x;
        }
        if !abajo.is_empty() {
            t += ":";
        }
        self.emite(l, &t);
        self.sangria += 1;
        for (n, x) in abajo {
            self.junto(n, &x, " ");
        }
        self.sangria -= 1;
    }
    /// Sigue en la línea actual si es la suya; si no, empieza otra.
    fn junto(&mut self, l: usize, t: &str, sep: &str) {
        if l != 0 && l == self.linea && !self.s.ends_with(':') {
            self.pega(sep);
            self.pega(t);
        } else {
            self.emite(l, t);
        }
    }

    // ---------------------------------------------------------------- animaciones (ATL)

    fn atl(&mut self, i: Option<Id>) -> Res<()> {
        let Some(i) = i else { return Ok(()) };
        self.dentro(|e| {
            e.gasta()?;
            let p = e.p;
            let n = e.s.len();
            if p.campo(i, "animation").is_some_and(|x| p.si(x)) {
                e.emite(0, "animation");
            }
            let mut previa = "";
            for x in p.dato(i, "statements").map(|s| p.lista(s)).unwrap_or_default() {
                let c = corta(p.clase(*x));
                // Dos grupos seguidos de la misma clase se fundirían: los separaba un `pass`.
                if c == previa && matches!(c, "RawParallel" | "RawChoice" | "RawChild" | "RawOn") {
                    e.emite(0, "pass");
                }
                e.paso_atl(*x, previa)?;
                previa = c;
            }
            if e.s.len() == n {
                e.emite(0, "pass");
            }
            Ok(())
        })
    }
    fn paso_atl(&mut self, i: Id, previa: &str) -> Res<()> {
        self.gasta()?;
        let p = self.p;
        let l = self.linea_de(i);
        let c = corta(p.clase(i));
        let cab = |e: &Self, b: Id| e.linea_de(b).saturating_sub(1);
        match c {
            "RawMultipurpose" => {
                let mut t: Vec<String> = vec![];
                let dur = self.campo_expr(i, "duration").unwrap_or_default();
                if let Some(w) = self.campo_expr(i, "warp_function") {
                    t.push(format!("warp {w} {dur}"));
                } else if let Some(w) = p.dato_texto(i, "warper") {
                    t.push(format!("{w} {dur}"));
                }
                let con_tiempo = !t.is_empty();
                let mut v: Vec<(usize, String)> = vec![];
                for x in p.dato(i, "properties").map(|x| p.lista(x)).unwrap_or_default() {
                    if let [k, x] = p.lista(*x) {
                        v.push((self.linea_expr(*x), format!("{} {}", self.expr(*k), self.expr(*x))));
                    }
                }
                for x in p.dato(i, "splines").map(|x| p.lista(x)).unwrap_or_default() {
                    if let [k, x] = p.lista(*x) && let [nudos @ .., fin] = p.lista(*x) {
                        let n: String = nudos.iter().map(|n| format!(" knot {}", self.expr(*n))).collect();
                        v.push((self.linea_expr(*fin), format!("{} {}{n}", self.expr(*k), self.expr(*fin))));
                    }
                }
                if let Some(r) = p.dato_texto(i, "revolution") {
                    v.push((0, r.into()));
                }
                if let Some(r) = self.campo_expr(i, "circles").filter(|r| r != "0") {
                    v.push((0, format!("circles {r}")));
                }
                for (k, x) in p.dato(i, "expressions").map(|x| p.lista(x)).unwrap_or_default().iter().enumerate() {
                    if let [x, w] = p.lista(*x) {
                        let w = if p.nada(*w) { String::new() } else { format!(" with {}", self.expr(*w)) };
                        v.push((self.linea_expr(*x), format!("{}{}{w}", if k > 0 { "pass " } else { "" }, self.expr(*x))));
                    }
                }
                if con_tiempo && v.iter().any(|x| x.0 > l) {
                    self.clausulas(l, &t[0], v);
                    return Ok(());
                }
                t.extend(v.into_iter().map(|x| x.1));
                let t = if t.is_empty() { "pass".into() } else { t.join(" ") };
                if previa == "RawMultipurpose" { self.junto(l, &t, ", ") } else { self.emite(l, &t) }
            }
            "RawBlock" => {
                self.emite(cab(self, i), "block:");
                self.atl(Some(i))?;
            }
            "RawContainsExpr" => self.emite(l, &format!("contains {}", self.campo_expr(i, "expression").unwrap_or_default())),
            "RawChild" | "RawParallel" => {
                for b in p.dato(i, if c == "RawChild" { "children" } else { "blocks" }).map(|x| p.lista(x)).unwrap_or_default() {
                    self.emite(cab(self, *b), if c == "RawChild" { "contains:" } else { "parallel:" });
                    self.atl(Some(*b))?;
                }
            }
            "RawChoice" => {
                for x in p.dato(i, "choices").map(|x| p.lista(x)).unwrap_or_default() {
                    let [n, b] = p.lista(*x) else { continue };
                    let n = match self.expr(*n) {
                        n if n == "1.0" => String::new(),
                        n => format!(" {n}"),
                    };
                    self.emite(cab(self, *b), &format!("choice{n}:"));
                    self.atl(Some(*b))?;
                }
            }
            "RawOn" => {
                // Varios nombres pueden compartir bloque.
                let mut g: Vec<(Id, Vec<String>)> = vec![];
                for (k, b) in p.dato(i, "handlers").map(|x| p.mapa(x)).unwrap_or_default() {
                    match g.iter_mut().find(|x| x.0 == *b) {
                        Some(x) => x.1.push(self.expr(*k)),
                        None => g.push((*b, vec![self.expr(*k)])),
                    }
                }
                g.sort_by_key(|x| self.linea_de(x.0));
                for (b, n) in g {
                    self.emite(cab(self, b), &format!("on {}:", n.join(", ")));
                    self.atl(Some(b))?;
                }
            }
            "RawRepeat" => {
                let n = self.campo_expr(i, "repeats").map(|n| format!(" {n}")).unwrap_or_default();
                if previa == "RawMultipurpose" { self.junto(l, &format!("repeat{n}"), ", ") } else { self.emite(l, &format!("repeat{n}")) }
            }
            "RawTime" => self.emite(l, &format!("time {}", self.campo_expr(i, "time").unwrap_or_default())),
            "RawFunction" => self.emite(l, &format!("function {}", self.campo_expr(i, "expr").unwrap_or_default())),
            "RawEvent" => self.emite(l, &format!("event {}", self.campo_expr(i, "name").unwrap_or_default())),
            _ => self.nota(l, format!("animación {c} sin conversión")),
        }
        Ok(())
    }

    // ---------------------------------------------------------------- pantallas

    fn pantalla(&mut self, i: Id, l: usize) -> Res<()> {
        let p = self.p;
        if corta(p.clase(i)) != "SLScreen" {
            self.nota(l, "pantalla en el lenguaje antiguo, sin conversión".into());
            return Ok(());
        }
        let cab = format!("screen {}{}", p.dato_texto(i, "name").unwrap_or("?"), self.parametros(p.dato(i, "parameters")));
        self.contenido(i, l, &cab, true, true)
    }
    /// Propiedades e hijos de un bloque de pantalla, intercalados por su línea.
    fn contenido(&mut self, i: Id, l: usize, cab: &str, obligado: bool, pantalla: bool) -> Res<()> {
        self.gasta()?;
        let p = self.p;
        enum Pieza {
            Clave(String),
            Hijo(Id),
            Atl(Id),
        }
        let mut v: Vec<(usize, Pieza)> = vec![];
        for x in p.dato(i, "keyword").map(|x| p.lista(x)).unwrap_or_default() {
            if let [k, x] = p.lista(*x) {
                v.push((self.linea_expr(*x), Pieza::Clave(format!("{} {}", self.expr(*k), self.expr(*x)))));
            }
        }
        let mut t = cab.to_string();
        if let Some(x) = p.dato_texto(i, "variable") && !pantalla && corta(p.clase(i)) == "SLDisplayable" {
            t += &format!(" as {x}");
        }
        if let Some(x) = p.dato_texto(i, "tag").filter(|_| pantalla) {
            v.push((0, Pieza::Clave(format!("tag {x}"))));
        }
        if let Some(a) = p.dato(i, "atl_transform") {
            v.push((self.linea_de(a).saturating_sub(1), Pieza::Atl(a)));
        }
        let hijos = p.dato(i, "children").map(|x| p.lista(x)).unwrap_or_default();
        // El patrón de un `for` con varias variables se guarda como primera sentencia.
        let salta = usize::from(corta(p.clase(i)) == "SLFor" && p.dato_texto(i, "variable") == Some("_sl2_i"));
        for x in hijos.iter().skip(salta) {
            v.push((self.linea_de(*x), Pieza::Hijo(*x)));
        }
        v.sort_by_key(|x| x.0);
        let mut resto = vec![];
        for (n, x) in v {
            match x {
                Pieza::Clave(k) if n <= l && n > 0 => {
                    t += " ";
                    t += &k;
                }
                x => resto.push((n, x)),
            }
        }
        if resto.is_empty() && !obligado {
            self.emite(l, &t);
            return Ok(());
        }
        self.emite(l, &format!("{t}:"));
        self.dentro(|e| {
            if resto.is_empty() {
                e.emite(0, "pass");
            }
            let mut clave = false;
            for (n, x) in resto {
                match x {
                    Pieza::Clave(k) if clave => e.junto(n, &k, " "),
                    Pieza::Clave(k) => {
                        e.emite(n, &k);
                        clave = true;
                    }
                    Pieza::Atl(a) => {
                        e.emite(n, "at transform:");
                        e.atl(Some(a))?;
                        clave = false;
                    }
                    Pieza::Hijo(h) => {
                        e.hijo(h)?;
                        clave = false;
                    }
                }
            }
            Ok(())
        })
    }
    fn hijo(&mut self, i: Id) -> Res<()> {
        self.gasta()?;
        let p = self.p;
        let l = self.linea_de(i);
        let c = corta(p.clase(i));
        match c {
            "SLDisplayable" => {
                let n = match p.dato_texto(i, "name").filter(|n| !n.is_empty()) {
                    Some(n) => n.to_string(),
                    None => self.nombre_visible(i),
                };
                let a = p.dato(i, "positional").map(|x| self.palabras(x)).filter(|x| !x.is_empty()).map(|x| format!(" {x}")).unwrap_or_default();
                self.contenido(i, l, &format!("{n}{a}"), false, false)?;
            }
            "SLIf" | "SLShowIf" => {
                for (k, x) in p.dato(i, "entries").map(|x| p.lista(x)).unwrap_or_default().iter().enumerate() {
                    let [cond, b] = p.lista(*x) else { continue };
                    let t = if p.nada(*cond) { "else".into() } else { format!("{} {}", if k > 0 { "elif" } else if c == "SLIf" { "if" } else { "showif" }, self.expr(*cond)) };
                    let n = if k == 0 { l } else { self.linea_de(*b) };
                    self.contenido(*b, n, &t, true, false)?;
                }
            }
            "SLFor" => {
                let mut var = p.dato_texto(i, "variable").unwrap_or("?").to_string();
                if var == "_sl2_i" && let Some(x) = p.dato(i, "children").and_then(|x| p.lista(x).first()) {
                    let c = p.dato(*x, "code").map(|c| self.codigo(c)).unwrap_or_default();
                    var = c.trim_end().strip_suffix("= _sl2_i").unwrap_or(&c).trim().to_string();
                }
                let ind = self.campo_expr(i, "index_expression").map(|x| format!(" index {x}")).unwrap_or_default();
                self.contenido(i, l, &format!("for {var}{ind} in {}", self.campo_expr(i, "expression").unwrap_or_default()), true, false)?;
            }
            "SLPython" => {
                let c = p.dato(i, "code").map(|c| self.codigo(c)).unwrap_or_default();
                if c.starts_with('\n') { self.python(l, "python", &c) } else { self.emite(l, &format!("$ {c}")) }
            }
            "SLDefault" => self.emite(l, &format!("default {} = {}", p.dato_texto(i, "variable").unwrap_or("?"), self.campo_expr(i, "expression").unwrap_or_default())),
            "SLUse" => {
                let d = p.dato(i, "target");
                let a = self.argumentos(p.dato(i, "args"));
                let mut t = match d {
                    // Una expresión y no el nombre de otra pantalla.
                    Some(d) if corta(p.clase(d)) == "PyExpr" => format!("use expression {}{}", self.expr(d), if a.is_empty() { "" } else { " pass " }),
                    Some(d) => format!("use {}", self.expr(d)),
                    None => "use ?".into(),
                };
                t += &a;
                if let Some(x) = self.campo_expr(i, "id") {
                    t += &format!(" id {x}");
                }
                match p.dato(i, "block") {
                    Some(b) => self.contenido(b, l, &t, true, false)?,
                    None => self.emite(l, &t),
                }
            }
            "SLCustomUse" => {
                let a = p.dato(i, "positional").map(|x| self.palabras(x)).filter(|x| !x.is_empty()).map(|x| format!(" {x}")).unwrap_or_default();
                let t = format!("{}{a}", p.dato_texto(i, "target").unwrap_or("?"));
                match p.dato(i, "block") {
                    Some(b) => self.contenido(b, l, &t, false, false)?,
                    None => self.emite(l, &t),
                }
            }
            "SLTransclude" => self.emite(l, "transclude"),
            "SLPass" => self.emite(l, "pass"),
            "SLBreak" => self.emite(l, "break"),
            "SLContinue" => self.emite(l, "continue"),
            "SLBlock" => self.contenido(i, l, "pass", false, false)?,
            _ => self.nota(l, format!("elemento de pantalla {c} sin conversión")),
        }
        Ok(())
    }
    /// Antes de la 7.4 no se guardaba el nombre de la sentencia: se deduce de lo que crea y de su estilo.
    fn nombre_visible(&self, i: Id) -> String {
        let p = self.p;
        let que = match p.dato(i, "displayable").map(|d| &p.v[d]) {
            Some(Val::Nombre(a, b)) => format!("{a}.{b}"),
            _ => String::new(),
        };
        let estilo = p.dato_texto(i, "style").unwrap_or("");
        match (corta(&que), estilo) {
            ("MultiBox", "hbox" | "vbox" | "fixed" | "grid") => estilo.into(),
            ("Window", "frame") => "frame".into(),
            ("Window", _) => "window".into(),
            ("Text", _) => "text".into(),
            ("Button", _) => "button".into(),
            ("_textbutton", _) => "textbutton".into(),
            ("_imagebutton", _) => "imagebutton".into(),
            ("_label", _) => "label".into(),
            ("_key", _) => "key".into(),
            ("_add", _) => "add".into(),
            ("_hotspot", _) => "hotspot".into(),
            ("_hotbar", _) => "hotbar".into(),
            ("_imagemap", _) => "imagemap".into(),
            ("sl2bar", _) => "bar".into(),
            ("sl2vbar", _) => "vbar".into(),
            ("sl2viewport", _) => "viewport".into(),
            ("sl2vpgrid", _) => "vpgrid".into(),
            ("sl2add", _) => "add".into(),
            ("Null", _) => "null".into(),
            ("OnEvent", _) => "on".into(),
            (n, _) => n.trim_start_matches("sl2").trim_start_matches('_').to_lowercase(),
        }
    }
}
/// Literal de Python con el estilo que usa Ren'Py en las traducciones.
fn texto_python(t: &str) -> String {
    let mut s = String::from("\"");
    for c in t.chars() {
        match c {
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '\r' => s.push_str("\\r"),
            '\t' => s.push_str("\\t"),
            '"' => s.push_str("\\\""),
            _ => s.push(c),
        }
    }
    s + "\""
}
/// Sigue el código Python línea a línea para saber si una empieza dentro de un texto o de paréntesis.
#[derive(Default)]
struct Python {
    nivel: usize,
    /// Comillas que cierran el texto abierto.
    texto: Option<(char, usize)>,
    barra: bool,
}
impl Python {
    fn libre(&self) -> bool {
        self.nivel == 0 && self.texto.is_none() && !self.barra
    }
    fn linea(&mut self, t: &str) {
        self.barra = false;
        let c: Vec<char> = t.chars().collect();
        let mut i = 0;
        while i < c.len() {
            let tres = |q: char| c[i..].iter().take(3).filter(|x| **x == q).count() == 3;
            match (self.texto, c[i]) {
                (_, '\\') => {
                    if i + 1 == c.len() {
                        self.barra = true;
                    }
                    i += 1;
                }
                (Some((q, 3)), x) if x == q && tres(q) => {
                    self.texto = None;
                    i += 2;
                }
                (Some((q, 1)), x) if x == q => self.texto = None,
                (Some(_), _) => {}
                (None, q @ ('"' | '\'')) => {
                    if tres(q) {
                        self.texto = Some((q, 3));
                        i += 2;
                    } else {
                        self.texto = Some((q, 1));
                    }
                }
                (None, '#') => break,
                (None, '(' | '[' | '{') => self.nivel += 1,
                (None, ')' | ']' | '}') => self.nivel = self.nivel.saturating_sub(1),
                _ => {}
            }
            i += 1;
        }
        // Un texto de una sola comilla no pasa de línea salvo con barra.
        if matches!(self.texto, Some((_, 1))) && !self.barra {
            self.texto = None;
        }
    }
}
