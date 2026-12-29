//! Tablas de cada versión de V8, generadas por `examples/tablas_v8.rs` de las fuentes y los binarios oficiales de Node.
use rustc_hash::FxHashMap;
use std::sync::{Arc, OnceLock};

/// Primero las de Node y después las de Electron, que comprime los punteros.
const TEXTOS: [([u32; 2], &str); 9] = [
    ([10, 2], include_str!("tablas/10.2.txt")),
    ([11, 3], include_str!("tablas/11.3.txt")),
    ([12, 4], include_str!("tablas/12.4.txt")),
    ([13, 6], include_str!("tablas/13.6.txt")),
    ([14, 6], include_str!("tablas/14.6.txt")),
    ([12, 4], include_str!("tablas/e12.4.txt")),
    ([13, 6], include_str!("tablas/e13.6.txt")),
    ([14, 6], include_str!("tablas/e14.6.txt")),
    ([15, 6], include_str!("tablas/e15.6.txt")),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operando {
    /// Registro o inmediato con signo, que ensanchan los prefijos.
    Reg, Lista, Con, Sin,
    /// De tamaño fijo, en bytes.
    Fijo(u8),
}

pub struct Forma {
    pub nombre: &'static str,
    pub ops: Vec<Operando>,
}

pub type Lectura = FxHashMap<(u32, u32), Arc<[u16]>>;

pub struct Tabla {
    pub version: [u32; 2],
    /// Bytes de una palabra: 8, o 4 con punteros comprimidos.
    pub w: usize,
    /// Códigos del serializador.
    pub serie: FxHashMap<&'static str, u32>,
    /// Raíces en orden: nombre y, si es una cadena, su texto.
    pub raices: Vec<(&'static str, Option<Arc<[u16]>>)>,
    /// Operando del registro `r0`.
    pub registro0: i32,
    /// Bits que preceden al destino en la tabla de manejadores.
    pub manejador: u32,
    /// La longitud de las matrices es un entero corriente, sin marcar.
    pub largo_crudo: bool,
    pub formas: Vec<Forma>,
    pub internas: Vec<&'static str>,
    pub intrinsecas: Vec<&'static str>,
    pub mensajes: Vec<(&'static str, &'static str)>,
    pub contexto: Vec<&'static str>,
    pub typeof_: Vec<&'static str>,
    /// Posición y tamaño de los campos fijos, y si son una referencia o un entero marcado.
    campos: FxHashMap<(&'static str, &'static str), (usize, usize, bool)>,
    /// Campos de `ScopeInfo` en su orden: los que no tienen sitio fijo, sin él.
    pub ambito: Vec<(&'static str, Option<usize>)>,
    bits: FxHashMap<(&'static str, &'static str), (u32, u32)>,
    enumeraciones: FxHashMap<&'static str, Vec<(&'static str, u32)>>,
    /// Versión completa de la compilación oficial de la que sale la tabla.
    completa: Vec<u32>,
    /// Cadenas del montón de solo lectura por página y desplazamiento, para cada compilación conocida del motor. Desde la
    /// 12.4 las distingue una suma de comprobación.
    lectura: Vec<(Option<u32>, Lectura)>,
}

/// Texto de una cadena de C.
fn escapes(t: &str) -> Arc<[u16]> {
    let mut r = String::new();
    let mut c = t.chars().peekable();
    while let Some(x) = c.next() {
        if x != '\\' { r.push(x); continue }
        r.push(match c.next() {
            Some('x') => { let mut n = 0; for _ in 0..2 { if let Some(d) = c.peek().and_then(|d| d.to_digit(16)) { n = n * 16 + d; c.next(); } } char::from_u32(n).unwrap_or('\u{fffd}') }
            Some('n') => '\n', Some('t') => '\t', Some('r') => '\r', Some('a') => '\x07', Some('b') => '\x08', Some('v') => '\x0b', Some('f') => '\x0c', Some('0') => '\0',
            Some(o) => o,
            None => '\\',
        });
    }
    r.encode_utf16().collect()
}

impl Tabla {
    fn leer(version: [u32; 2], s: &'static str) -> Tabla {
        let mut t = Tabla { version, w: if s.contains("\tt\t") { 4 } else { 8 }, serie: FxHashMap::default(), raices: vec![], registro0: 0, manejador: 0, largo_crudo: false, formas: vec![], internas: vec![], intrinsecas: vec![], mensajes: vec![], contexto: vec![], typeof_: vec![], campos: FxHashMap::default(), ambito: vec![], bits: FxHashMap::default(), enumeraciones: FxHashMap::default(), completa: vec![], lectura: vec![] };
        let mut clase = "";
        let mut seccion = "";
        let mut tipos: FxHashMap<&str, &str> = FxHashMap::default();
        for l in s.lines() {
            if let Some(n) = l.strip_prefix('[').and_then(|l| l.strip_suffix(']')) { seccion = n; if n == "lectura" { t.lectura.push((None, Lectura::default())) } continue }
            if l.is_empty() || l.starts_with('#') { continue }
            let c: Vec<&'static str> = l.split('\t').collect();
            let n = |i: usize| c.get(i).and_then(|x| x.parse::<u32>().ok());
            let a = c[0];
            match seccion {
                "version" => t.completa = a.split('.').filter_map(|x| x.parse().ok()).collect(),
                "lectura" => { let Some(u) = t.lectura.last_mut() else { continue }; if a == "suma" { u.0 = n(1) } else if let (Some(p), Some(d), Some(x)) = (n(0), n(1), c.get(2).and_then(|x| x.strip_prefix('"'))) { u.1.insert((p, d), escapes(x)); } }
                "constantes" => match a { "registro0" => t.registro0 = c.get(1).and_then(|x| x.parse().ok()).unwrap_or(0), "largo" => t.largo_crudo = true, _ => t.manejador = n(1).unwrap_or(0) },
                "serie" => { t.serie.insert(a, n(1).unwrap_or(u32::MAX)); }
                "raices" => t.raices.push((a, c.get(1).and_then(|x| x.strip_prefix('"')).or((a == "empty_string").then_some("")).map(escapes))),
                "operandos" => { tipos.insert(a, c.get(1).copied().unwrap_or("")); }
                "instrucciones" => t.formas.push(Forma { nombre: a, ops: c.get(2).into_iter().flat_map(|o| o.split(',')).filter(|o| !o.is_empty()).map(|o| match tipos.get(o).copied() {
                    Some("s") if o == "Imm" => Operando::Con,
                    Some("s") if o == "RegList" || o == "RegOutList" => Operando::Lista,
                    Some("s") => Operando::Reg,
                    Some("u") => Operando::Sin,
                    Some("2") => Operando::Fijo(2),
                    _ => Operando::Fijo(1),
                }).collect() }),
                "internas" => t.internas.push(a),
                "intrinsecas" => t.intrinsecas.push(a),
                "mensajes" => t.mensajes.push((a, c.get(1).copied().unwrap_or(""))),
                "contexto" => t.contexto.push(c.get(1).copied().unwrap_or(a)),
                "clases" => {
                    let campo = c.get(3).copied().unwrap_or("");
                    if a != clase { clase = a }
                    let p = n(1).map(|x| x as usize);
                    if a == "ScopeInfo" { t.ambito.push((campo, p)) }
                    if let Some(p) = p { let x = n(2).map_or(t.w, |x| x as usize); t.campos.insert((a, campo), (p, x, x == 8 || n(2).is_none())); }
                }
                "bits" => { t.bits.insert((a, c.get(1).copied().unwrap_or("")), (n(2).unwrap_or(0), n(3).unwrap_or(0))); }
                "enumeraciones" => match n(2) { Some(v) => t.enumeraciones.entry(a).or_default().push((c[1], v)), None => if a == "TypeOf" { t.typeof_.push(c.get(1).copied().unwrap_or("")) } },
                _ => {}
            }
        }
        t
    }

    /// Las tablas de esa versión: puede haber una para cada disposición de la memoria.
    pub fn de(version: [u32; 4]) -> impl Iterator<Item = &'static Tabla> {
        static T: [OnceLock<Tabla>; TEXTOS.len()] = [const { OnceLock::new() }; TEXTOS.len()];
        TEXTOS.iter().zip(&T).filter(move |(t, _)| t.0 == version[..2]).map(|(t, c)| c.get_or_init(|| Tabla::leer(t.0, t.1)))
    }

    /// Las cadenas de solo lectura, si el archivo lo escribió un motor con el mismo montón.
    pub fn lectura(&self, version: [u32; 4], suma: Option<u32>) -> Option<&Lectura> {
        self.lectura.iter().find(|l| if l.0.is_some() { suma == l.0 } else { self.completa == version }).map(|l| &l.1)
    }
    /// ¿Distingue el archivo la compilación del motor, además de su versión?
    pub fn con_suma(&self) -> bool { self.lectura.iter().any(|l| l.0.is_some()) }
    pub fn campo(&self, clase: &'static str, campo: &'static str) -> Result<(usize, usize, bool), String> { self.campos.get(&(clase, campo)).copied().ok_or_else(|| format!("campo {campo} de {clase} desconocido")) }
    /// Lo que ocupa un objeto de esa clase, en palabras. El relleno del final puede no existir y no cambia el resultado.
    pub fn palabras(&self, clase: &str) -> usize { self.campos.iter().filter(|c| c.0.0 == clase && !c.0.1.contains("padding")).map(|c| c.1.0 + c.1.1).max().unwrap_or(0).div_ceil(self.w) }
    /// Dónde acaban los campos fijos de esa clase, relleno incluido.
    pub fn fin(&self, clase: &str) -> usize { self.campos.iter().filter(|c| c.0.0 == clase).map(|c| c.1.0 + c.1.1).max().unwrap_or(0) }
    pub fn bits(&self, e: &'static str, campo: &'static str, v: u32) -> u32 { self.bits.get(&(e, campo)).map_or(0, |&(d, a)| v >> d & ((1u64 << a) - 1) as u32) }
    pub fn valor(&self, e: &'static str, n: &str) -> Option<u32> { self.enumeraciones.get(e)?.iter().find(|x| x.0 == n).map(|x| x.1) }
    pub fn enumerado(&self, e: &'static str, v: u32) -> &'static str { self.enumeraciones.get(e).and_then(|l| l.iter().find(|x| x.1 == v)).map_or("", |x| x.0) }
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn se_leen() {
        assert_eq!(TEXTOS.iter().filter(|(v, _)| Tabla::de([v[0], v[1], 0, 0]).any(|t| t.w == 4)).count(), 7);
        for (v, s) in TEXTOS {
            let t = Tabla::leer(v, s);
            assert!(t.registro0 < -5 && t.manejador >= 3 && t.raices.len() > 700 && t.formas.len() < 256 && t.internas.len() > 400 && t.intrinsecas.len() > 10 && t.mensajes.len() > 300, "{v:?}");
            assert!(t.formas.iter().any(|f| f.nombre == "Return") && t.ambito.len() > 10 && t.typeof_.len() == 9);
            // Un tipo de operando sin declarar se leería con otra anchura.
            let parte = |n: &str| s.split_once(&format!("[{n}]\n")).unwrap().1.split("\n[").next().unwrap().lines().map(|l| l.split('\t').collect::<Vec<_>>()).collect::<Vec<_>>();
            let tipos = parte("operandos");
            for i in parte("instrucciones") { for o in i.get(2).into_iter().flat_map(|o| o.split(',')).filter(|o| !o.is_empty()) { assert!(tipos.iter().any(|t| t[0] == o), "{v:?}: operando {o} de {}", i[0]) } }
            assert!(!s.contains("\nENTRADA") && !s.contains("\nFOR_EACH"), "{v:?}: macro sin desplegar");
            t.campo("SharedFunctionInfo", "flags").unwrap();
            t.campo("BytecodeArray", "constant_pool").unwrap();
            assert_eq!(t.enumerado("FunctionKind", 0), "kNormalFunction");
        }
        assert_eq!(*escapes("\\\"\\x1fz\\\\"), *"\"\x1fz\\".encode_utf16().collect::<Vec<_>>());
    }
}
