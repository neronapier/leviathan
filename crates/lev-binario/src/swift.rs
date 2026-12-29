//! Nombres de Swift 5 (`$s…`). Cubre entidades, tipos, genéricos corrientes y metadatos; ante una construcción que no se
//! conoce devuelve `None` y se conserva el nombre original.
//!
//! La codificación es una pila: cada operador saca sus operandos y deja el resultado.

#[derive(Clone, Copy, Debug, PartialEq)]
enum Clase {
    Ident,
    Modulo,
    /// Estructura, clase, enumeración, protocolo o alias: vale como tipo y como contexto.
    Nominal,
    Tipo,
    Entidad,
    /// Lista vacía (`y`), que también es el tipo `()`.
    Vacio,
    /// Marca del primer elemento de una lista (`_`).
    Primero,
    Variadico,
    /// `throws`, `async`…
    Efecto,
    Requisito,
    Firma,
    Conformidad,
}
use Clase::*;

#[derive(Clone, Debug)]
struct Nodo {
    c: Clase,
    t: String,
    /// De un tipo función: parámetros y lo que sigue a ellos. De una tupla: (etiqueta, tipo).
    partes: Option<(Vec<(String, String)>, String)>,
}

fn nodo(c: Clase, t: impl Into<String>) -> Nodo {
    Nodo { c, t: t.into(), partes: None }
}

const TOPE: usize = 8192;

struct Lector<'a> {
    b: &'a [u8],
    p: usize,
    pila: Vec<Nodo>,
    sust: Vec<Nodo>,
    palabras: Vec<String>,
}

pub fn legible(n: &str) -> Option<String> {
    let cuerpo = n.strip_prefix("$s").or_else(|| n.strip_prefix("$S"))?;
    if !cuerpo.is_ascii() {
        return None;
    }
    // Lo que LLVM añade tras un punto no es de Swift.
    let (cuerpo, resto) = cuerpo.split_at(cuerpo.find('.').unwrap_or(cuerpo.len()));
    let mut l = Lector { b: cuerpo.as_bytes(), p: 0, pila: vec![], sust: vec![], palabras: vec![] };
    let mut antes = None;
    while l.p < l.b.len() {
        // Tras una entidad completa, lo que no se entiende son variantes que crea el compilador.
        if let [e] = &l.pila[..]
            && e.c == Entidad
        {
            antes = Some(e.t.clone());
        }
        if l.operador().is_none() || l.pila.last().is_some_and(|n| n.t.len() > TOPE) {
            let marca = l.b[..l.p.min(l.b.len())].iter().rposition(|c| *c == b'T').is_some();
            return antes.filter(|_| marca).map(|a| format!("{a} (variante del compilador)"));
        }
    }
    let [x] = &l.pila[..] else { return antes.map(|a| format!("{a} (variante del compilador)")) };
    (matches!(x.c, Entidad | Nominal | Tipo | Modulo)).then(|| if resto.is_empty() { x.t.clone() } else { format!("{} ({resto})", x.t) })
}

/// Tipos de la biblioteca estándar con una sola letra.
fn estandar(c: u8) -> Option<&'static str> {
    Some(match c {
        b'a' => "Array",
        b'b' => "Bool",
        b'D' => "Dictionary",
        b'd' => "Double",
        b'f' => "Float",
        b'h' => "Set",
        b'I' => "DefaultIndices",
        b'i' => "Int",
        b'J' => "Character",
        b'N' => "ClosedRange",
        b'n' => "Range",
        b'O' => "ObjectIdentifier",
        b'P' => "UnsafePointer",
        b'p' => "UnsafeMutablePointer",
        b'q' => "Optional",
        b'R' => "UnsafeBufferPointer",
        b'r' => "UnsafeMutableBufferPointer",
        b'S' => "String",
        b's' => "Substring",
        b'u' => "UInt",
        b'V' => "UnsafeRawPointer",
        b'v' => "UnsafeMutableRawPointer",
        b'W' => "UnsafeRawBufferPointer",
        b'w' => "UnsafeMutableRawBufferPointer",
        b'B' => "BinaryFloatingPoint",
        b'E' => "Encodable",
        b'e' => "Decodable",
        b'F' => "FloatingPoint",
        b'G' => "RandomNumberGenerator",
        b'H' => "Hashable",
        b'j' => "Numeric",
        b'K' => "BidirectionalCollection",
        b'k' => "RandomAccessCollection",
        b'L' => "Comparable",
        b'l' => "Collection",
        b'M' => "MutableCollection",
        b'm' => "RangeReplaceableCollection",
        b'Q' => "Equatable",
        b'T' => "Sequence",
        b't' => "IteratorProtocol",
        b'U' => "UnsignedInteger",
        b'X' => "RangeExpression",
        b'x' => "Strideable",
        b'Y' => "RawRepresentable",
        b'y' => "StringProtocol",
        b'Z' => "SignedInteger",
        b'z' => "BinaryInteger",
        _ => return None,
    })
}

fn parametro(nivel: u32, i: u32) -> String {
    let mut s = String::new();
    let mut i = i;
    loop {
        s.push((b'A' + (i % 26) as u8) as char);
        i /= 26;
        if i == 0 {
            break;
        }
    }
    if nivel > 0 { format!("{s}{nivel}") } else { s }
}

impl Lector<'_> {
    fn sig(&mut self) -> Option<u8> {
        self.p += 1;
        self.b.get(self.p - 1).copied()
    }
    fn si(&mut self, c: u8) -> bool {
        let r = self.b.get(self.p) == Some(&c);
        self.p += usize::from(r);
        r
    }
    fn natural(&mut self) -> Option<u32> {
        let ini = self.p;
        let mut n = 0u32;
        while let Some(c @ b'0'..=b'9') = self.b.get(self.p) {
            n = n.checked_mul(10)?.checked_add((c - b'0').into())?;
            self.p += 1;
        }
        (self.p > ini).then_some(n)
    }
    /// `_` es 0, `0_` es 1…
    fn indice(&mut self) -> Option<u32> {
        if self.si(b'_') {
            return Some(0);
        }
        let n = self.natural()?;
        self.si(b'_').then(|| n.checked_add(1))?
    }
    fn generico(&mut self) -> Option<String> {
        if self.si(b'd') {
            let nivel = self.indice()?.checked_add(1)?;
            return Some(parametro(nivel, self.indice()?));
        }
        if self.si(b'z') {
            return Some(parametro(0, 0));
        }
        Some(parametro(0, self.indice()?.checked_add(1)?))
    }

    fn poner(&mut self, n: Nodo) -> Option<()> {
        self.pila.push(n);
        Some(())
    }
    /// Deja el nodo en la pila y lo recuerda para las abreviaturas.
    fn recordar(&mut self, n: Nodo) -> Option<()> {
        self.sust.push(n.clone());
        self.poner(n)
    }
    fn saca(&mut self, c: Clase) -> Option<Nodo> {
        self.pila.pop_if(|n| n.c == c)
    }
    fn saca_tipo(&mut self) -> Option<Nodo> {
        self.pila.pop_if(|n| matches!(n.c, Tipo | Nominal))
    }
    fn contexto(&mut self) -> Option<String> {
        self.pila.pop_if(|n| matches!(n.c, Ident | Modulo | Nominal | Entidad | Tipo)).map(|n| n.t)
    }
    fn protocolo(&mut self) -> Option<String> {
        if let Some(n) = self.saca(Nominal) {
            return Some(n.t);
        }
        let n = self.pila.pop_if(|n| matches!(n.c, Ident | Entidad))?;
        Some(if n.c == Entidad { n.t } else { format!("{}.{}", self.contexto()?, n.t) })
    }
    fn nombre(&mut self) -> Option<String> {
        self.saca(Ident).map(|n| n.t)
    }

    fn identificador(&mut self) -> Option<()> {
        let mut con_palabras = false;
        if self.si(b'0') {
            if self.b.get(self.p) == Some(&b'0') {
                // Punycode: solo para nombres que no son ASCII.
                return None;
            }
            con_palabras = true;
        }
        let mut s = String::new();
        loop {
            while con_palabras && let Some(c) = self.b.get(self.p).copied().filter(u8::is_ascii_alphabetic) {
                self.p += 1;
                con_palabras = c.is_ascii_lowercase();
                s += self.palabras.get((c.to_ascii_lowercase() - b'a') as usize)?;
            }
            if self.si(b'0') {
                break;
            }
            let n = self.natural()? as usize;
            let t = self.b.get(self.p..self.p.checked_add(n)?)?;
            self.p += n;
            let t = std::str::from_utf8(t).ok()?;
            self.trocear(t);
            s += t;
            if !con_palabras {
                break;
            }
        }
        if s.is_empty() || s.len() > TOPE {
            return None;
        }
        self.recordar(nodo(Ident, s))
    }

    /// Las palabras de cada identificador se numeran para abreviar los siguientes.
    fn trocear(&mut self, t: &str) {
        let b = t.as_bytes();
        let mut ini = None;
        for i in 0..=b.len() {
            let c = b.get(i).copied().unwrap_or(0);
            if let Some(k) = ini {
                let previo = b[i - 1];
                if c == b'_' || c == 0 || (!previo.is_ascii_uppercase() && c.is_ascii_uppercase()) {
                    if i - k >= 2 && self.palabras.len() < 26 {
                        self.palabras.push(t[k..i].to_string());
                    }
                    ini = None;
                }
            }
            if ini.is_none() && c != 0 && c != b'_' && !c.is_ascii_digit() {
                ini = Some(i);
            }
        }
    }

    fn operador(&mut self) -> Option<()> {
        match self.sig()? {
            b'0'..=b'9' => {
                self.p -= 1;
                self.identificador()
            }
            b'y' => self.poner(nodo(Vacio, "()")),
            b'_' => self.poner(nodo(Primero, "")),
            b'd' => self.poner(nodo(Variadico, "")),
            b's' => self.poner(nodo(Modulo, "Swift")),
            b'x' => self.poner(nodo(Tipo, "A")),
            b'q' => {
                let t = self.generico()?;
                self.poner(nodo(Tipo, t))
            }
            b'S' => self.abreviado(),
            b'A' => self.sustituciones(),
            b'B' => self.interno(),
            b'C' | b'V' | b'O' | b'P' | b'a' => {
                let n = self.nombre()?;
                let c = self.contexto()?;
                self.recordar(nodo(Nominal, format!("{c}.{n}")))
            }
            b'E' => {
                let firma = self.saca(Firma).map_or(String::new(), |f| f.t);
                let m = self.contexto()?;
                let t = self.saca_tipo()?.t;
                self.poner(nodo(Nominal, format!("(extension in {m}):{t}{firma}")))
            }
            b'G' => {
                let mut grupos = vec![];
                loop {
                    let mut g = vec![];
                    while let Some(t) = self.saca_tipo() {
                        g.push(t.t);
                    }
                    g.reverse();
                    grupos.push(g.join(", "));
                    if self.saca(Vacio).is_some() {
                        break;
                    }
                    self.saca(Primero)?;
                }
                let t = self.saca(Nominal)?.t;
                // Los argumentos de cada nivel van con su tipo; aquí solo se distingue el más interno.
                let propios = grupos.remove(0);
                let t = match (grupos.is_empty(), t.rsplit_once('.')) {
                    (false, Some((fuera, dentro))) if grupos.len() == 1 && !grupos[0].is_empty() => format!("{fuera}<{}>.{dentro}", grupos[0]),
                    (true, _) => t,
                    _ if grupos.iter().all(String::is_empty) => t,
                    _ => return None,
                };
                let t = match (t.as_str(), propios.as_str()) {
                    (_, "") => t,
                    ("Swift.Array", e) => format!("[{e}]"),
                    ("Swift.Optional", e) => format!("{e}?"),
                    ("Swift.Dictionary", e) if e.matches(", ").count() == 1 => format!("[{}]", e.replace(", ", " : ")),
                    (t, e) => format!("{t}<{e}>"),
                };
                self.recordar(nodo(Nominal, t))
            }
            b't' => {
                let mut v = vec![];
                if self.saca(Vacio).is_none() {
                    loop {
                        let primero = self.saca(Primero).is_some();
                        let mas = if self.saca(Variadico).is_some() { "..." } else { "" };
                        let e = self.nombre().unwrap_or_default();
                        v.push((e, self.saca_tipo()?.t + mas));
                        if primero {
                            break;
                        }
                    }
                }
                v.reverse();
                let t = v.iter().map(|(e, t)| if e.is_empty() { t.clone() } else { format!("{e}: {t}") }).collect::<Vec<_>>().join(", ");
                self.poner(Nodo { c: Tipo, t: format!("({t})"), partes: Some((v, String::new())) })
            }
            b'z' => self.envolver("inout "),
            b'n' => self.envolver("__owned "),
            b'h' => self.envolver("__shared "),
            b'm' => {
                let t = self.saca_tipo()?.t;
                self.poner(nodo(Tipo, format!("{t}.Type")))
            }
            b'p' => {
                let mut v = vec![];
                if self.saca(Vacio).is_none() {
                    loop {
                        let primero = self.saca(Primero).is_some();
                        v.push(self.protocolo()?);
                        if primero {
                            break;
                        }
                    }
                }
                v.reverse();
                self.poner(nodo(Tipo, if v.is_empty() { "Any".into() } else { v.join(" & ") }))
            }
            b'X' => match self.sig()? {
                b'E' => self.funcion(""),
                b'B' => self.funcion("@convention(block) "),
                b'C' => self.funcion("@convention(c) "),
                b'K' => self.funcion("@autoclosure "),
                b'f' => self.funcion("@convention(thin) "),
                b'l' => {
                    self.saca(Vacio)?;
                    self.poner(nodo(Tipo, "Swift.AnyObject"))
                }
                b'w' => self.envolver("weak "),
                b'o' => self.envolver("unowned "),
                b'D' => Some(()),
                _ => None,
            },
            b'Y' => match self.sig()? {
                b'a' => self.poner(nodo(Efecto, " async")),
                b'b' => self.poner(nodo(Efecto, "@Sendable ")),
                b'K' => {
                    let t = self.saca_tipo()?.t;
                    self.poner(nodo(Efecto, format!(" throws({t})")))
                }
                _ => None,
            },
            b'K' => self.poner(nodo(Efecto, " throws")),
            b'c' => self.funcion(""),
            b'l' => self.firma(&[1]),
            b'r' => {
                let mut n = vec![];
                while !self.si(b'l') {
                    n.push(if self.si(b'z') { 0 } else { self.indice()?.checked_add(1)? });
                    if n.len() > 16 {
                        return None;
                    }
                }
                self.firma(&n)
            }
            b'R' => self.requisito(),
            b'Q' => {
                let base = match self.sig()? {
                    b'z' => "A".to_string(),
                    b'y' => self.generico()?,
                    _ => return None,
                };
                let t = self.asociado(&base)?;
                self.recordar(nodo(Tipo, t))
            }
            b'o' => {
                let clase = match self.sig()? {
                    b'i' => " infix",
                    b'p' => " prefix",
                    b'P' => " postfix",
                    _ => return None,
                };
                const SIGNOS: &[u8; 26] = b"& @/= >    <*!|+?%-~   ^ .";
                let n = self.nombre()?;
                let s: Option<String> = n.bytes().map(|c| SIGNOS.get(c.wrapping_sub(b'a') as usize).filter(|c| **c != b' ').map(|c| *c as char)).collect();
                self.poner(nodo(Ident, s? + clase))
            }
            b'L' => {
                let n = if self.si(b'L') {
                    let privado = self.nombre()?;
                    format!("({} in {privado})", self.nombre()?)
                } else {
                    let i = self.indice()?;
                    format!("{} #{}", self.nombre()?, i.checked_add(1)?)
                };
                self.poner(nodo(Ident, n))
            }
            b'F' => {
                let firma = self.saca(Firma).map_or(String::new(), |f| f.t);
                self.funcion("")?;
                let t = self.con_etiquetas()?;
                let n = self.nombre()?;
                let c = self.contexto()?;
                self.poner(nodo(Entidad, format!("{c}.{n}{firma}{t}")))
            }
            b'f' => self.especial(),
            b'v' => {
                let t = self.saca_tipo()?.t;
                let n = self.nombre()?;
                let c = self.contexto()?;
                let a = self.accesor()?;
                self.poner(nodo(Entidad, format!("{c}.{n}{a} : {t}")))
            }
            b'i' => {
                let firma = self.saca(Firma).map_or(String::new(), |f| f.t);
                let t = self.con_etiquetas()?;
                let c = self.contexto()?;
                let a = self.accesor()?;
                self.poner(nodo(Entidad, format!("{c}.subscript{a} : {firma}{t}")))
            }
            b'Z' => {
                let t = self.saca(Entidad)?.t;
                self.poner(nodo(Entidad, format!("static {t}")))
            }
            b'D' => {
                let t = self.saca_tipo()?;
                (self.p == self.b.len()).then(|| self.pila.push(t))
            }
            b'N' => self.de_tipo("type metadata for "),
            b'M' => {
                let clase = self.sig()?;
                if clase == b'c' {
                    let c = self.conformidad()?;
                    return self.poner(nodo(Entidad, format!("protocol conformance descriptor for {c}")));
                }
                self.de_tipo(match clase {
                    b'a' => "type metadata accessor for ",
                    b'n' => "nominal type descriptor for ",
                    b'p' => "protocol descriptor for ",
                    b'm' => "metaclass for ",
                    b'f' => "full type metadata for ",
                    b'P' => "generic type metadata pattern for ",
                    b'r' => "type metadata completion function for ",
                    b'i' => "type metadata instantiation function for ",
                    b'I' => "type metadata instantiation cache for ",
                    b'l' => "type metadata singleton initialization cache for ",
                    b'F' => "reflection metadata field descriptor for ",
                    b'B' => "reflection metadata builtin descriptor for ",
                    b'o' => "class metadata base offset for ",
                    b'u' => "method lookup function for ",
                    b'L' => "lazy cache variable for type metadata for ",
                    b'D' => "demangling cache variable for type metadata for ",
                    _ => return None,
                })
            }
            b'W' => match self.sig()? {
                b'V' => self.de_tipo("value witness table for "),
                b'v' => {
                    let t = match self.sig()? {
                        b'd' => "direct field offset for ",
                        b'i' => "indirect field offset for ",
                        _ => return None,
                    };
                    self.prefijo(t)
                }
                c @ (b'P' | b'a' | b'l' | b'L') => {
                    let t = match c {
                        b'P' => "protocol witness table for ",
                        b'a' => "protocol witness table accessor for ",
                        b'l' => "lazy protocol witness table accessor for type ",
                        _ => "lazy protocol witness table cache variable for type ",
                    };
                    let k = self.conformidad()?;
                    let k = if matches!(c, b'l' | b'L') { k.replacen(" : ", " and conformance ", 1).rsplit_once(" in ").map(|p| p.0.to_string())? } else { k };
                    self.poner(nodo(Entidad, format!("{t}{k}")))
                }
                b'O' => match self.sig()? {
                    b'e' => self.de_tipo("outlined consume of "),
                    b'y' => self.de_tipo("outlined copy of "),
                    b'h' => self.de_tipo("outlined destroy of "),
                    b'c' => self.de_tipo("outlined init with copy of "),
                    b'b' => self.de_tipo("outlined init with take of "),
                    b'd' => self.de_tipo("outlined assign with copy of "),
                    b'f' => self.de_tipo("outlined assign with take of "),
                    _ => None,
                },
                _ => None,
            },
            b'T' => match self.sig()? {
                b'o' => self.prefijo("@objc "),
                b'O' => self.prefijo("@nonobjc "),
                b'D' => self.prefijo("dynamic "),
                b'c' => self.prefijo("curry thunk of "),
                b'm' => self.prefijo("merged "),
                b'j' => self.prefijo("dispatch thunk of "),
                b'q' => self.prefijo("method descriptor for "),
                b'Y' => self.resto_asincrono("suspend resume partial function for "),
                b'Q' => self.resto_asincrono("await resume partial function for "),
                b'u' => self.prefijo("async function pointer to "),
                b'A' => {
                    if self.pila.is_empty() { self.poner(nodo(Entidad, "partial apply forwarder")) } else { self.prefijo("partial apply forwarder for ") }
                }
                b'W' => {
                    let e = self.saca(Entidad)?.t;
                    let c = self.conformidad()?;
                    self.poner(nodo(Entidad, format!("protocol witness for {e} in conformance {c}")))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn envolver(&mut self, p: &str) -> Option<()> {
        let t = self.saca_tipo()?.t;
        self.poner(nodo(Tipo, format!("{p}{t}")))
    }
    fn prefijo(&mut self, p: &str) -> Option<()> {
        let t = self.saca(Entidad)?.t;
        self.poner(nodo(Entidad, format!("{p}{t}")))
    }
    fn de_tipo(&mut self, p: &str) -> Option<()> {
        let t = self.saca_tipo()?.t;
        self.poner(nodo(Entidad, format!("{p}{t}")))
    }
    fn resto_asincrono(&mut self, p: &str) -> Option<()> {
        let i = self.indice()?;
        let t = self.saca(Entidad)?.t;
        self.poner(nodo(Entidad, format!("({i}) {p}{t}")))
    }

    fn abreviado(&mut self) -> Option<()> {
        match self.sig()? {
            b'o' => self.poner(nodo(Modulo, "__C")),
            b'C' => self.poner(nodo(Modulo, "__C_Synthesized")),
            b'g' => {
                let t = self.saca_tipo()?;
                let t = if t.t.contains(" -> ") { format!("({})", t.t) } else { t.t };
                self.recordar(nodo(Tipo, format!("{t}?")))
            }
            b'c' => {
                // Tipos de la biblioteca de concurrencia.
                let t = match self.sig()? {
                    b'A' => "Actor",
                    b'C' => "CheckedContinuation",
                    b'c' => "UnsafeContinuation",
                    b'E' => "CancellationError",
                    b'e' => "UnownedSerialExecutor",
                    b'F' => "Executor",
                    b'f' => "SerialExecutor",
                    b'G' => "TaskGroup",
                    b'g' => "ThrowingTaskGroup",
                    b'I' => "AsyncIteratorProtocol",
                    b'i' => "AsyncSequence",
                    b'J' => "UnownedJob",
                    b'M' => "MainActor",
                    b'P' => "TaskPriority",
                    b'S' => "AsyncStream",
                    b's' => "AsyncThrowingStream",
                    b'T' => "Task",
                    b't' => "UnsafeCurrentTask",
                    _ => return None,
                };
                self.poner(nodo(Nominal, format!("Swift.{t}")))
            }
            c => {
                self.p -= 1;
                let n = if c.is_ascii_digit() { self.natural()? } else { 1 };
                let t = estandar(self.sig()?)?;
                self.repetir(nodo(Nominal, format!("Swift.{t}")), n)
            }
        }
    }

    fn repetir(&mut self, n: Nodo, veces: u32) -> Option<()> {
        if veces > 2048 {
            return None;
        }
        (0..veces).for_each(|_| self.pila.push(n.clone()));
        Some(())
    }

    fn sustituciones(&mut self) -> Option<()> {
        let mut veces = None;
        loop {
            match self.sig()? {
                c if c.is_ascii_alphabetic() => {
                    let n = self.sust.get((c.to_ascii_lowercase() - b'a') as usize)?.clone();
                    self.repetir(n, veces.take().unwrap_or(1))?;
                    if c.is_ascii_uppercase() {
                        return Some(());
                    }
                }
                b'_' => {
                    let n = self.sust.get(veces.map_or(26, |v| v as usize + 27))?.clone();
                    return self.poner(n);
                }
                _ => {
                    self.p -= 1;
                    veces = Some(self.natural()?);
                }
            }
        }
    }

    fn interno(&mut self) -> Option<()> {
        let t = match self.sig()? {
            b'b' => "BridgeObject".into(),
            b'o' => "NativeObject".into(),
            b'O' => "UnknownObject".into(),
            b'p' => "RawPointer".into(),
            b'w' => "Word".into(),
            b'B' => "UnsafeValueBuffer".into(),
            b't' => "SILToken".into(),
            b'i' => format!("Int{}", self.indice()?.checked_sub(1)?),
            b'f' => format!("FPIEEE{}", self.indice()?.checked_sub(1)?),
            b'v' => {
                let n = self.indice()?.checked_sub(1)?;
                let e = self.saca(Tipo)?.t;
                format!("Vec{n}x{}", e.strip_prefix("Builtin.")?)
            }
            _ => return None,
        };
        self.poner(nodo(Tipo, format!("Builtin.{t}")))
    }

    /// Tipo función: resultado, parámetros y efectos.
    fn funcion(&mut self, prefijo: &str) -> Option<()> {
        let (mut antes, mut efectos) = (prefijo.to_string(), String::new());
        while let Some(e) = self.saca(Efecto) {
            // El orden escrito es `async throws`, y así se van sacando al revés.
            if e.t.starts_with('@') { antes.insert_str(0, &e.t) } else { efectos.insert_str(0, &e.t) }
        }
        let efectos = if efectos.contains("async") { format!(" async{}", efectos.replace(" async", "")) } else { efectos };
        let par = match self.saca(Vacio) {
            Some(_) => vec![],
            None => {
                let t = self.saca_tipo()?;
                match t.partes {
                    Some((v, cola)) if cola.is_empty() => v,
                    _ => vec![(String::new(), t.t)],
                }
            }
        };
        let ret = match self.saca(Vacio) {
            Some(n) => n.t,
            None => self.saca_tipo()?.t,
        };
        let cola = format!("{efectos} -> {ret}");
        let t = par.iter().map(|(e, t)| if e.is_empty() { t.clone() } else { format!("{e}: {t}") }).collect::<Vec<_>>().join(", ");
        self.poner(Nodo { c: Tipo, t: format!("{antes}({t}){cola}"), partes: Some((par, cola)) })
    }

    /// Saca un tipo función y las etiquetas de sus parámetros: `(a: Int, _: Int) -> Int`.
    fn con_etiquetas(&mut self) -> Option<String> {
        let f = self.saca(Tipo)?;
        let (par, cola) = f.partes.filter(|p| !p.1.is_empty())?;
        let mut v = vec![];
        if self.saca(Vacio).is_some() || par.is_empty() {
            v = par.into_iter().map(|p| p.1).collect();
        } else {
            for (_, t) in par.into_iter().rev() {
                let e = if self.saca(Primero).is_some() { "_".into() } else { self.nombre()? };
                v.push(format!("{e}: {t}"));
            }
            v.reverse();
        }
        Some(format!("({}){cola}", v.join(", ")))
    }

    fn accesor(&mut self) -> Option<&'static str> {
        Some(match self.sig()? {
            b'p' => "",
            b'g' => ".getter",
            b's' => ".setter",
            b'r' => ".read",
            b'M' => ".modify",
            b'm' => ".materializeForSet",
            b'w' => ".willset",
            b'W' => ".didset",
            b'G' => ".getter",
            b'i' => ".init",
            b'a' => match self.sig()? {
                b'u' => ".unsafeMutableAddressor",
                b'O' => ".owningMutableAddressor",
                b'o' => ".nativeOwningMutableAddressor",
                _ => return None,
            },
            b'l' => match self.sig()? {
                b'u' => ".unsafeAddressor",
                _ => return None,
            },
            _ => return None,
        })
    }

    fn especial(&mut self) -> Option<()> {
        let t = match self.sig()? {
            c @ (b'C' | b'c') => {
                let firma = self.saca(Firma).map_or(String::new(), |f| f.t);
                let t = self.con_etiquetas()?;
                let ctx = self.contexto()?;
                format!("{ctx}.{}{firma}{t}", if c == b'C' { "__allocating_init" } else { "init" })
            }
            b'D' => format!("{}.__deallocating_deinit", self.contexto()?),
            b'd' => format!("{}.deinit", self.contexto()?),
            b'Z' => format!("{}.__isolated_deallocating_deinit", self.contexto()?),
            b'E' => format!("{}.__ivar_destroyer", self.contexto()?),
            b'e' => format!("{}.__ivar_initializer", self.contexto()?),
            c @ (b'U' | b'u') => {
                let i = self.indice()?.checked_add(1)?;
                let firma = self.saca(Firma).map_or(String::new(), |f| f.t);
                let t = self.saca_tipo()?.t;
                format!("{}closure #{i} {firma}{t} in {}", if c == b'u' { "implicit " } else { "" }, self.contexto()?)
            }
            b'A' => {
                let i = self.indice()?;
                format!("default argument {i} of {}", self.contexto()?)
            }
            _ => return None,
        };
        self.poner(nodo(Entidad, t))
    }

    fn asociado(&mut self, base: &str) -> Option<String> {
        // Puede ir precedido del protocolo que lo declara.
        self.saca(Nominal);
        let n = self.nombre()?;
        // `4Base7ProtoP…`: el protocolo se escribe después del nombre.
        Some(format!("{base}.{n}"))
    }

    fn requisito(&mut self) -> Option<()> {
        let c = self.sig()?;
        let t = match c {
            b's' => {
                let a = self.saca_tipo()?.t;
                format!("{a} == {}", self.saca_tipo()?.t)
            }
            b't' | b'c' => {
                let g = self.generico()?;
                let t = self.saca_tipo()?.t;
                if c == b't' { format!("{g} == {t}") } else { format!("{g}: {t}") }
            }
            b'p' | b'T' => {
                let g = self.generico()?;
                let a = self.asociado(&g)?;
                self.sust.push(nodo(Tipo, a.clone()));
                if c == b'p' { format!("{a}: {}", self.protocolo()?) } else { format!("{a} == {}", self.saca_tipo()?.t) }
            }
            b'Q' => {
                let a = self.saca_tipo()?.t;
                format!("{a}: {}", self.protocolo()?)
            }
            b'l' => {
                let g = self.generico()?;
                self.si(b'C').then(|| format!("{g}: AnyObject"))?
            }
            b'z' | b'd' | b'_' | b'0'..=b'9' => {
                self.p -= 1;
                let g = self.generico()?;
                format!("{g}: {}", self.protocolo()?)
            }
            _ => return None,
        };
        self.poner(nodo(Requisito, t))
    }

    fn firma(&mut self, cuantos: &[u32]) -> Option<()> {
        let mut r = vec![];
        while let Some(n) = self.saca(Requisito) {
            r.push(n.t);
        }
        r.reverse();
        let mut v = vec![];
        for (nivel, n) in cuantos.iter().enumerate() {
            if *n > 64 {
                return None;
            }
            v.extend((0..*n).map(|i| parametro(nivel as u32, i)));
        }
        let donde = if r.is_empty() { String::new() } else { format!(" where {}", r.join(", ")) };
        self.poner(nodo(Firma, format!("<{}{donde}>", v.join(", "))))
    }

    /// Tipo, protocolo y módulo en que se declara.
    fn conformidad(&mut self) -> Option<String> {
        if let Some(c) = self.saca(Conformidad) {
            return Some(c.t);
        }
        let firma = self.saca(Firma).map_or(String::new(), |f| f.t + " ");
        let m = self.pila.pop_if(|n| matches!(n.c, Ident | Modulo))?.t;
        let p = self.protocolo()?;
        let t = self.saca_tipo()?.t;
        Some(format!("{firma}{t} : {p} in {m}"))
    }
}

#[cfg(test)]
mod pruebas {
    use super::legible;

    #[test]
    fn nombres_corrientes() {
        for (a, b) in [
            ("$s4main3fooyySiF", "main.foo(Swift.Int) -> ()"),
            ("$sSi", "Swift.Int"),
            ("$s4main3barC3baz3zimyAC_tF", "main.bar.baz(zim: main.bar) -> ()"),
            ("$s8mangling14varargsVsArray3arr1nySaySiG_SStF", "mangling.varargsVsArray(arr: [Swift.Int], n: Swift.String) -> ()"),
            ("$s4test3StrCACycfC", "test.Str.__allocating_init() -> test.Str"),
            ("$s4main6FiguraC4areaSdvg", "main.Figura.area.getter : Swift.Double"),
        ] {
            assert_eq!(legible(a).as_deref(), Some(b), "{a}");
        }
        assert_eq!(legible("$s"), None);
        assert_eq!(legible("$s99999999999x"), None);
    }

    /// `SWIFT_NOMBRES=manglings.txt` (el del repositorio de Swift): cuántos se traducen y cuántos coinciden.
    #[test]
    fn lista_oficial() {
        let Some(r) = std::env::var_os("SWIFT_NOMBRES") else { return };
        let t = std::fs::read_to_string(r).unwrap();
        let (mut n, mut hay, mut ok) = (0, 0, 0);
        for l in t.lines() {
            let Some((a, b)) = l.split_once(" --") else { continue };
            let a = a.trim().trim_start_matches('_');
            if !a.starts_with("$s") && !a.starts_with("$S") {
                continue;
            }
            let b = b.trim_start_matches(['-', '>', ' ']);
            let b = if b.starts_with("{") { b.split_once("} ").map_or(b, |x| x.1) } else { b };
            n += 1;
            if let Some(x) = legible(a) {
                hay += 1;
                if x == b { ok += 1 } else { println!("{a}\n   {x}\n   {b}") }
            }
        }
        println!("{n} nombres, {hay} traducidos, {ok} idénticos");
    }
}
