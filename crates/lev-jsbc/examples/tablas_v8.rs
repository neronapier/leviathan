//! Genera la tabla de datos de una versión de V8: `tablas_v8 <carpeta v8/src> <binario oficial> <«Node x» o «Electron x»>`.
//!
//! Electron de 64 bits comprime los punteros y aísla la memoria: sus tablas salen de las mismas fuentes con esas opciones.
//!
//! De las fuentes salen las instrucciones, las funciones internas, los mensajes, los campos de cada objeto y los bits de
//! cada indicador; del binario, la tabla de raíces en su orden real, que depende de cómo se compiló.
use std::collections::HashMap;
use std::fmt::Write;
use std::path::Path;

/// Macros de C de unos cuantos archivos, con las condiciones ya resueltas.
#[derive(Default)]
struct Macros { m: HashMap<String, (Option<Vec<String>>, String)>, cuerpo: String }

const DEFINIDAS: &[&str] = &["V8_INTL_SUPPORT", "V8_ENABLE_WEBASSEMBLY", "V8_ENABLE_MAGLEV", "V8_TARGET_ARCH_X64", "V8_HOST_ARCH_64_BIT", "V8_TARGET_ARCH_64_BIT", "V8_SFI_NEEDS_PADDING", "V8_ENABLE_SPARKPLUG_PLUS", "V8_ENABLE_TDZ_HOLE"];
const COMPRIMIDA: &[&str] = &["V8_COMPRESS_POINTERS", "V8_COMPRESS_POINTERS_IN_SHARED_CAGE", "V8_31BIT_SMIS_ON_64BIT_ARCH", "V8_ENABLE_SANDBOX", "V8_EXTERNAL_CODE_SPACE", "V8_STATIC_ROOTS"];

/// Las opciones que cambian de una compilación a otra se deducen del propio binario.
static ELECTRON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn electron() -> bool { ELECTRON.load(std::sync::atomic::Ordering::Relaxed) }
static REPARTO: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn definida(a: &str) -> bool { DEFINIDAS.contains(&a) || if electron() { COMPRIMIDA.contains(&a) } else { a == "TAGGED_SIZE_8_BYTES" } || a == "V8_ENABLE_LEAPTIERING" && REPARTO.load(std::sync::atomic::Ordering::Relaxed) }

fn condicion(c: &str) -> bool {
    c.split("||").any(|o| o.split("&&").all(|a| {
        let a = a.trim();
        let (no, a) = a.strip_prefix('!').map_or((false, a), |a| (true, a.trim()));
        let a = a.trim_start_matches("defined").trim_matches(|c: char| c == '(' || c == ')' || c.is_whitespace());
        (definida(a) || a == "1") != no
    }))
}
fn sin_comentarios(t: &str) -> String {
    let b: Vec<char> = t.chars().collect();
    let (mut r, mut i) = (String::new(), 0);
    while i < b.len() {
        match (b[i], b.get(i + 1)) {
            ('/', Some('/')) => while i < b.len() && b[i] != '\n' { i += 1 },
            ('/', Some('*')) => { i += 2; while i + 1 < b.len() && (b[i] != '*' || b[i + 1] != '/') { if b[i] == '\n' { r.push('\n') } i += 1 } i += 2; r.push(' ') }
            ('"', _) => { r.push('"'); i += 1; while i < b.len() && b[i] != '"' { if b[i] == '\\' { r.push(b[i]); i += 1 } r.push(b[i]); i += 1 } r.push('"'); i += 1 }
            (c, _) => { r.push(c); i += 1 }
        }
    }
    r
}
fn id(c: char) -> bool { c.is_ascii_alphanumeric() || c == '_' }
/// Primer identificador de `t` desde `p`: (comienzo, fin). Salta los textos entre comillas.
fn siguiente(t: &str, p: usize) -> Option<(usize, usize)> {
    let b = t.as_bytes();
    let mut i = p;
    while i < b.len() {
        if b[i] == b'"' { i += 1; while i < b.len() && b[i] != b'"' { i += 1 + (b[i] == b'\\') as usize } i += 1; continue }
        if b[i].is_ascii_alphabetic() || b[i] == b'_' { let e = t[i..].find(|c| !id(c)).map_or(t.len(), |n| i + n); return Some((i, e)) }
        if b[i].is_ascii_digit() { while i < b.len() && id(b[i] as char) { i += 1 } continue }
        i += 1;
    }
    None
}
/// Argumentos de una llamada cuyo paréntesis está en `p`, y dónde acaba.
fn argumentos(t: &str, p: usize) -> Option<(Vec<String>, usize)> {
    let (mut v, mut n, mut ini, mut com) = (vec![], 0, p + 1, false);
    let mut esc = false;
    for (i, c) in t[p..].char_indices() {
        let i = p + i;
        if com { if esc { esc = false } else if c == '\\' { esc = true } else if c == '"' { com = false } continue }
        match c {
            '"' => com = true,
            '(' | '{' | '[' => n += 1,
            ')' | '}' | ']' => { n -= 1; if n == 0 { v.push(t[ini..i].trim().to_string()); return Some((v, i + 1)) } }
            ',' if n == 1 => { v.push(t[ini..i].trim().to_string()); ini = i + 1 }
            _ => {}
        }
    }
    None
}

impl Macros {
    fn lee(&mut self, p: &Path) {
        let Ok(t) = std::fs::read_to_string(p) else { return };
        let t = sin_comentarios(&t.replace("\\\n", " "));
        let mut pila: Vec<(bool, bool)> = vec![];
        for l in t.lines() {
            let vivo = pila.iter().all(|x| x.0);
            let Some(d) = l.trim().strip_prefix('#') else { if vivo { self.cuerpo.push_str(l); self.cuerpo.push('\n') } continue };
            let d = d.trim();
            let (ord, resto) = d.split_at(d.find(|c: char| !c.is_ascii_alphabetic()).unwrap_or(d.len()));
            match ord {
                "if" => { let c = condicion(resto); pila.push((c, c)) }
                "ifdef" => { let c = definida(resto.trim()); pila.push((c, c)) }
                "ifndef" => { let c = !definida(resto.trim()); pila.push((c, c)) }
                "elif" => if let Some(x) = pila.last_mut() { x.0 = !x.1 && condicion(resto); x.1 |= x.0 },
                "else" => if let Some(x) = pila.last_mut() { x.0 = !x.1; x.1 = true },
                "endif" => { pila.pop(); }
                "define" if vivo => {
                    let r = resto.trim();
                    let e = r.find(|c| !id(c)).unwrap_or(r.len());
                    let (n, c) = r.split_at(e);
                    let (ps, c) = if c.starts_with('(') { let (v, f) = argumentos(c, 0).unwrap(); (Some(v), &c[f..]) } else { (None, c) };
                    self.m.insert(n.into(), (ps, c.trim().into()));
                }
                _ => {}
            }
        }
    }
    fn expande(&self, t: &str, prof: u32) -> String {
        assert!(prof < 60, "macros sin fin");
        let (mut r, mut p) = (String::new(), 0);
        while let Some((i, e)) = siguiente(t, p) {
            r.push_str(&t[p..i]);
            let n = &t[i..e];
            p = e;
            match self.m.get(n) {
                Some((None, c)) if c != n => r.push_str(&self.expande(c, prof + 1)),
                Some((Some(ps), c)) if t[e..].trim_start().starts_with('(') => {
                    let q = e + t[e..].find('(').unwrap();
                    let (mut a, f) = argumentos(t, q).expect("paréntesis sin cerrar");
                    p = f;
                    if ps.last().is_some_and(|x| x == "...") { let k = ps.len() - 1; let resto = if a.len() > k { a.split_off(k).join(", ") } else { String::new() }; while a.len() < k { a.push(String::new()) } a.push(resto) }
                    let (mut s, mut q) = (String::new(), 0);
                    while let Some((i, e)) = siguiente(c, q) {
                        s.push_str(&c[q..i]);
                        let w = &c[i..e];
                        match ps.iter().position(|x| x == w || w == "__VA_ARGS__" && x == "...") { Some(k) => s.push_str(a.get(k).map_or("", |x| x)), None => s.push_str(w) }
                        q = e;
                    }
                    s.push_str(&c[q..]);
                    r.push_str(&self.expande(&s.replace(" ## ", "").replace("##", ""), prof + 1));
                }
                _ => r.push_str(n),
            }
        }
        r.push_str(&t[p..]);
        r
    }
    /// Cada entrada de una lista de macros, con sus argumentos.
    fn lista(&self, llamada: &str) -> Vec<(String, Vec<String>)> {
        let t = self.expande(llamada, 0);
        let (mut v, mut p) = (vec![], 0);
        while let Some((i, e)) = siguiente(&t, p) {
            p = e;
            if t[e..].starts_with('(') { let (a, f) = argumentos(&t, e).unwrap(); v.push((t[i..e].to_string(), a)); p = f }
        }
        v
    }
}

/// Tabla de nombres de las raíces, buscada en el binario: punteros seguidos a textos que empiezan por `undefined_value`.
fn raices(b: &[u8], primera: &str) -> Vec<String> {
    let u = |p: usize, n: usize| b.get(p..p + n).map_or(0, |x| x.iter().rev().fold(0u64, |s, y| s << 8 | *y as u64));
    let sec: Vec<[u64; 4]> = (0..u(0x3c, 2) as usize).map(|i| { let p = u(0x28, 8) as usize + i * 64; [u(p + 4, 4), u(p + 16, 8), u(p + 24, 8), u(p + 32, 8)] }).filter(|s| s[1] != 0).collect();
    let sitio = |va: u64| sec.iter().find(|s| s[0] != 8 && (s[1]..s[1] + s[3]).contains(&va)).map(|s| (s[2] + va - s[1]) as usize);
    let texto = |va: u64| { let p = sitio(va)?; let e = b.get(p..p + 200)?.iter().position(|x| *x == 0)?; let s = std::str::from_utf8(&b[p..p + e]).ok()?; (!s.is_empty() && s.bytes().all(|c| id(c as char))).then_some(s) };
    // El enlazador deja los punteros en su sitio o en la tabla de reubicaciones (`R_X86_64_RELATIVE`).
    let mut reub: HashMap<u64, u64> = HashMap::new();
    for s in sec.iter().filter(|s| s[0] == 4) { for p in (s[2] as usize..(s[2] + s[3]) as usize).step_by(24) { if u(p + 8, 8) == 8 { reub.insert(u(p, 8), u(p + 16, 8)); } } }
    let palabra = |va: u64| reub.get(&va).copied().unwrap_or_else(|| sitio(va).map_or(0, |p| u(p, 8)));
    let mut mejor = vec![];
    for p in memchr::memmem::find_iter(b, b"\0undefined_value\0") {
        let Some(s) = sec.iter().find(|s| s[0] != 8 && (s[2]..s[2] + s[3]).contains(&(p as u64 + 1))) else { continue };
        let va = s[1] + p as u64 + 1 - s[2];
        let mut quien: Vec<u64> = reub.iter().filter(|r| *r.1 == va).map(|r| *r.0).collect();
        quien.extend(memchr::memmem::find_iter(b, &va.to_le_bytes()).filter_map(|q| sec.iter().find(|s| s[0] != 8 && s[0] != 4 && (s[2]..s[2] + s[3]).contains(&(q as u64))).map(|s| s[1] + q as u64 - s[2])));
        for q in quien {
            let Some(q) = (0..16).map(|i| q - i * 8).find(|q| texto(palabra(*q)) == Some(primera)) else { continue };
            let v: Vec<String> = (0..).map_while(|i| texto(palabra(q + i * 8)).map(String::from)).collect();
            if v.len() > mejor.len() { mejor = v }
        }
    }
    assert!(mejor.len() > 300, "no se encuentra la tabla de raíces");
    mejor
}

/// Campos de una clase de Torque: (posición, bytes, nombre, tipo); los que se repiten o faltan a veces, sin posición.
struct Torque { t: String, bits: HashMap<String, String> }
impl Torque {
    fn lee(src: &Path) -> Torque {
        let mut v: Vec<_> = std::fs::read_dir(src.join("objects")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "tq")).collect();
        v.sort();
        v.push(src.join("builtins/base.tq"));
        let t: String = v.iter().map(|p| sin_comentarios(&std::fs::read_to_string(p).unwrap())).collect::<Vec<_>>().join("\n");
        let mut bits = HashMap::new();
        for (i, _) in t.match_indices("bitfield struct ") { let c = &t[i + 16..]; let w: Vec<&str> = c[..c.find('{').unwrap()].split_whitespace().collect(); bits.insert(w[0].to_string(), w[2].to_string()); }
        Torque { t, bits }
    }
    fn cuerpo(&self, cab: &str) -> Option<&str> {
        let i = self.t.match_indices(cab).find(|(i, _)| !self.t[i + cab.len()..].starts_with(id))?.0;
        let a = i + self.t[i..].find('{')?;
        if self.t[i..a].contains(';') { return Some("") }
        let f = a + self.t[a..].find("\n}")?;
        Some(&self.t[a + 1..f])
    }
    fn ancho(&self, t: &str) -> usize { match self.bits.get(t).map_or(t, |x| x) { "int8" | "uint8" => 1, "int16" | "uint16" => 2, "int32" | "uint32" | "uint31" | "float32" => 4, "void" => 0, "float64" => 8, _ => if electron() { 4 } else { 8 } } }
    fn marcado(&self, t: &str) -> bool { !matches!(self.bits.get(t).map_or(t, |x| x), "int8" | "uint8" | "int16" | "uint16" | "int32" | "uint32" | "uint31" | "float32" | "float64" | "void") }
    fn clase(&self, n: &str, sal: &mut String) -> Option<usize> {
        let cab = format!("class {n} extends ");
        let i = self.t.find(&cab)?;
        let padre = self.t[i + cab.len()..].split(|c: char| !id(c)).next()?;
        let mut p = if self.t.contains(&format!("class {padre} extends ")) && !matches!(padre, "HeapObject" | "Struct" | "TrustedObject" | "ExposedTrustedObject") { self.clase(padre, sal)? } else if !electron() { 8 } else if padre == "ExposedTrustedObject" { 8 } else { 4 };
        let c = &self.t[i..];
        let (a, z) = (c.find('{')?, c.find("\n}")?);
        for c in (if c[..a].contains(';') { "" } else { c.get(a + 1..z).unwrap_or("") }).split(';') {
            let mut c = c.trim();
            let mut vale = true;
            while c.starts_with('@') {
                let e = c.find(|x: char| !id(x) && x != '@').unwrap_or(c.len());
                let (a, r) = c.split_at(e);
                c = r.trim_start();
                if c.starts_with('(') { let f = c.find(')').unwrap(); let k = definida(c[1..f].trim()); if a == "@if" { vale = k } else if a == "@ifnot" { vale = !k } c = c[f + 1..].trim_start() }
            }
            if !vale || c.is_empty() { continue }
            let c = c.trim_start_matches("const ").trim_start_matches("weak ");
            let mut e = c.find(|x: char| !id(x)).unwrap_or(c.len());
            let nombre = &c[..e];
            let mut suelto = false;
            if c[e..].starts_with('?') { suelto = true; e += 1 }
            let r = c[e..].trim_start();
            let r = if r.starts_with('[') { suelto = true; let mut n = 0; let f = r.char_indices().find(|(_, x)| { n += (*x == '[') as i32 - (*x == ']') as i32; n == 0 }).unwrap().0; &r[f + 1..] } else { r };
            let tipo: String = r.trim_start_matches(':').split_whitespace().collect::<Vec<_>>().join("");
            let w = self.ancho(&tipo);
            if w == 0 { continue }
            // Con punteros comprimidos un campo marcado mide lo que un entero: se distinguen con una `t`.
            let m = if electron() && self.marcado(&tipo) { "t".to_string() } else { w.to_string() };
            if suelto { let _ = writeln!(sal, "{n}\t-\t{m}\t{nombre}"); } else { let _ = writeln!(sal, "{n}\t{p}\t{m}\t{nombre}"); p += w }
        }
        Some(p)
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let src = Path::new(&a[1]);
    let bin = std::fs::read(&a[2]).unwrap();
    REPARTO.store(memchr::memmem::find(&bin, b"MarkLazyDeoptimized\0").is_some(), std::sync::atomic::Ordering::Relaxed);
    ELECTRON.store(a[3].starts_with("Electron"), std::sync::atomic::Ordering::Relaxed);
    let mut s = String::new();
    let ver = std::fs::read_to_string(src.join("../include/v8-version.h")).unwrap();
    let num = |n: &str| ver.lines().find_map(|l| l.strip_prefix(&format!("#define {n} "))).unwrap().trim().to_string();
    let _ = writeln!(s, "# Generado por examples/tablas_v8.rs con las fuentes y el binario oficiales de {}. No se edita a mano.", a[3]);
    let _ = writeln!(s, "[version]\n{}.{}.{}.{}", num("V8_MAJOR_VERSION"), num("V8_MINOR_VERSION"), num("V8_BUILD_NUMBER"), num("V8_PATCH_LEVEL"));

    let de = |f: &[&str]| { let mut m = Macros::default(); for f in f { m.lee(&src.join(f)) } m };
    // Códigos del serializador.
    let m = de(&["snapshot/serializer-deserializer.h", "snapshot/references.h"]);
    let _ = writeln!(s, "[serie]");
    let espacios = enumera(&m, "SnapshotSpace");
    for (n, v) in &espacios { let _ = writeln!(s, "espacio.{n}\t{v}"); }
    for (n, v) in enumera(&m, "Bytecode") { let _ = writeln!(s, "{n}\t{v}"); }

    let m = de(&["init/heap-symbols.h"]);
    let mut textos: HashMap<String, String> = HashMap::new();
    for l in m.m.keys().filter(|k| k.contains("STRING") && k.ends_with("_LIST_GENERATOR")).cloned().collect::<Vec<_>>() {
        for (_, a) in m.lista(&format!("{l}(ENTRADA, _)")) { if let Some(t) = a.get(2) && t.starts_with('"') { textos.insert(a[1].clone(), une(t)); } }
    }
    for l in m.m.keys().filter(|k| k.contains("SYMBOL") && k.ends_with("_LIST_GENERATOR")).cloned().collect::<Vec<_>>() {
        for (_, a) in m.lista(&format!("{l}(ENTRADA, _)")) { if let Some(t) = a.last() && a.len() > 2 { textos.insert(a[1].clone(), une(t)); } }
    }
    // Operando del registro r0 y desplazamiento del destino en la tabla de manejadores.
    let marcos = std::fs::read_to_string(src.join("execution/frame-constants.h")).unwrap();
    let r0: i32 = marcos.split("kBytecodeArrayExpressionIndex = ").nth(1).and_then(|x| x.split(';').next()).and_then(|x| x.parse().ok()).expect("registros");
    let man = std::fs::read_to_string(src.join("codegen/handler-table.h")).unwrap();
    let ancho = man.split("HandlerOffsetField =").nth(1).and_then(|x| x.split(';').next()).and_then(|x| x.trim_end_matches('>').rsplit(',').next()).and_then(|x| x.trim().parse::<u32>().ok()).expect("manejadores");
    let _ = writeln!(s, "[constantes]\nregistro0\t{}\nmanejador\t{}", r0 - 4, 32 - ancho);
    // La longitud de las matrices era un entero marcado y pasó a ser uno corriente.
    let fijas = std::fs::read_to_string(src.join("objects/fixed-array-base.h")).or_else(|_| std::fs::read_to_string(src.join("objects/fixed-array.h"))).unwrap();
    if fijas.match_indices("class FixedArrayBase").any(|(i, _)| fijas[i..].split("\n}").next().is_some_and(|c| c.contains("uint32_t length_;"))) { let _ = writeln!(s, "largo\t4"); }
    let _ = writeln!(s, "[raices]");
    let lista = std::fs::read_to_string(src.join("roots/roots.h")).unwrap();
    let lista = sin_comentarios(&lista[lista.find("define STRONG_READ_ONLY_ROOT_LIST(V)").expect("lista de raíces")..]);
    let primera = lista.split("V(").nth(1).and_then(|x| x.split(',').nth(1)).expect("primera raíz").trim().to_string();
    for r in raices(&bin, &primera) { match textos.get(&r) { Some(t) => { let _ = writeln!(s, "{r}\t\"{t}"); } None => { let _ = writeln!(s, "{r}"); } } }

    let m = de(&["interpreter/bytecode-operands.h"]);
    let _ = writeln!(s, "[operandos]");
    for l in ["REGISTER_INPUT_OPERAND_TYPE_LIST", "REGISTER_OUTPUT_OPERAND_TYPE_LIST", "REGISTER_IN_OUT_OPERAND_TYPE_LIST", "UNSIGNED_SCALABLE_SCALAR_OPERAND_TYPE_LIST", "SIGNED_SCALABLE_SCALAR_OPERAND_TYPE_LIST", "UNSIGNED_FIXED_SCALAR_OPERAND_TYPE_LIST", "OPERAND_TYPE_LIST"] {
        if !m.m.contains_key(l) { continue }
        for (_, a) in m.lista(&format!("{l}(ENTRADA)")) {
            let k = a[1].trim_start_matches("OperandTypeInfo::k");
            // La última lista las reúne todas, y alguna solo está en ella.
            if k == "None" || s.contains(&format!("\n{}\t{}\n", a[0], match k { "ScalableSignedByte" => "s", "ScalableUnsignedByte" => "u", "FixedUnsignedByte" => "1", _ => "2" })) { continue }
            let _ = writeln!(s, "{}\t{}", a[0], match k { "ScalableSignedByte" => "s", "ScalableUnsignedByte" => "u", "FixedUnsignedByte" => "1", "FixedUnsignedShort" => "2", x => panic!("operando {x}") });
        }
    }
    let m = de(&["interpreter/bytecodes.h"]);
    let _ = writeln!(s, "[instrucciones]");
    let lista = if m.m["BYTECODE_LIST"].0.as_ref().unwrap().len() == 2 { "BYTECODE_LIST(ENTRADA, ENTRADA)" } else { "BYTECODE_LIST(ENTRADA)" };
    for (_, a) in m.lista(lista) {
        let corto = |x: &String| x.rsplit("::k").next().unwrap().to_string();
        let _ = writeln!(s, "{}\t{}\t{}", a[0], corto(&a[1]), a[2..].iter().map(corto).collect::<Vec<_>>().join(","));
    }
    let _ = writeln!(s, "[internas]");
    for (_, a) in de(&["base/macros.h", "common/globals.h", "runtime/runtime.h"]).lista("FOR_EACH_INTRINSIC(ENTRADA)") { let _ = writeln!(s, "{}", a[0]); }
    let _ = writeln!(s, "[intrinsecas]");
    for (_, a) in de(&["interpreter/interpreter-intrinsics.h"]).lista("INTRINSICS_LIST(ENTRADA)") { let _ = writeln!(s, "{}", a[0]); }
    let _ = writeln!(s, "[mensajes]");
    for (_, a) in de(&["common/message-template.h"]).lista("MESSAGE_TEMPLATES(ENTRADA)") { let _ = writeln!(s, "{}\t{}", a[0], une(&a[1])); }
    let _ = writeln!(s, "[contexto]");
    let m = de(&["objects/contexts.h"]);
    for (_, a) in m.lista("NATIVE_CONTEXT_FIELDS(ENTRADA)") { let _ = writeln!(s, "{}\t{}", a[0], a[2]); }

    let t = Torque::lee(src);
    let _ = writeln!(s, "[clases]");
    for c in ["SharedFunctionInfo", "BytecodeArray", "ScopeInfo", "UncompiledData", "UncompiledDataWithPreparseData", "InterpreterData", "ObjectBoilerplateDescription", "ArrayBoilerplateDescription", "RegExpBoilerplateDescription", "ClassBoilerplate", "TemplateObjectDescription", "Script", "SourceTextModuleInfo", "ClassPositions"] { t.clase(c, &mut s); }
    let _ = writeln!(s, "[bits]");
    // Los enteros grandes no se describen en Torque: signo, relleno si lo hay y longitud.
    let g = std::fs::read_to_string(src.join("objects/bigint.h")).unwrap();
    let n = g.split_once("kLengthFieldBits =").unwrap().1.split(';').next().unwrap().split_whitespace().collect::<Vec<_>>().join(" ");
    let n = match &n[..] { "30" => 30, "kMaxBitsBits - kSystemPointerSizeLog2 - kBitsPerByteLog2" if g.contains("kMaxBitsBits = 30;") => 24, x => panic!("longitud de los enteros grandes: {x}") };
    let _ = writeln!(s, "BigInt\tlength\t{}\t{n}", if g.contains("kPaddingBits =") { 32 - n } else { 1 });
    for b in ["ScopeFlags", "VariableProperties", "SharedFunctionInfoFlags", "SharedFunctionInfoFlags2", "JSRegExpFlags"] {
        let Some(c) = t.cuerpo(&format!("bitfield struct {b}")) else { continue };
        let mut p = 0;
        for f in c.split(';').map(str::trim).filter(|f| !f.is_empty()) {
            let v: Vec<&str> = f.split(':').map(str::trim).collect();
            let n: usize = v[2].split_whitespace().next().unwrap().parse().unwrap();
            let _ = writeln!(s, "{b}\t{}\t{p}\t{n}", v[0]);
            p += n;
        }
    }
    let _ = writeln!(s, "[enumeraciones]");
    for e in ["ScopeType", "VariableMode", "VariableAllocationInfo", "FunctionKind", "FunctionSyntaxKind"] {
        let Some(c) = t.cuerpo(&format!("enum {e}")) else { continue };
        for (i, x) in c.split(',').map(str::trim).filter(|x| !x.is_empty() && *x != "...").enumerate() { let _ = writeln!(s, "{e}\t{x}\t{i}"); }
    }
    for (f, e) in [("objects/function-kind.h", "FunctionKind"), ("objects/js-generator.h", "ResumeMode"), ("common/globals.h", "FunctionSyntaxKind"), ("common/globals.h", "VariableMode"), ("runtime/runtime.h", "ExtendedTypeofFlag"), ("../include/v8-callbacks.h", "ModuleImportPhase")] { if !s.contains(&format!("\n{e}\t")) { for (n, v) in enumera(&de(&[f]), e) { let _ = writeln!(s, "{e}\t{n}\t{v}"); } } }
    let m = de(&["interpreter/bytecode-flags-and-tokens.h", "interpreter/bytecode-flags.h"]);
    for (_, a) in m.lista("TYPEOF_LITERAL_LIST(ENTRADA)") { let _ = writeln!(s, "TypeOf\t{}", a[0]); }
    print!("{s}");
}

/// Une los trozos `"a" "b"` de un texto de C.
fn une(t: &str) -> String { if t.starts_with('"') {
    let (mut r, mut c, mut dentro) = (String::new(), t.chars(), false);
    while let Some(x) = c.next() { match x { '"' => dentro = !dentro, '\\' if dentro => { r.push(x); r.extend(c.next()) } _ if dentro => r.push(x), _ => {} } }
    r
} else { t.rsplit("::").next().unwrap_or(t).to_string() } }

/// Valores de un `enum`, con las expresiones sencillas que usa V8.
fn enumera(m: &Macros, n: &str) -> Vec<(String, i64)> {
    let t = &m.cuerpo;
    let Some(i) = ["enum class ", "enum "].iter().find_map(|k| t.match_indices(&format!("{k}{n}")).map(|x| x.0).find(|i| { let r = &t[i + k.len() + n.len()..]; !r.starts_with(id) && r.find('{') < r.find(';') })) else { return vec![] };
    let a = i + t[i..].find('{').unwrap();
    let c = m.expande(&t[a + 1..a + t[a..].find('}').unwrap()], 0);
    let (mut v, mut sig): (Vec<(String, i64)>, i64) = (vec![], 0);
    for x in c.split(',').map(str::trim).filter(|x| !x.is_empty()) {
        let (k, val) = x.split_once('=').map_or((x, None), |(k, v)| (k.trim(), Some(v.trim())));
        let valor = |e: &str, v: &[(String, i64)]| -> Option<i64> {
            e.split('+').map(|p| { let p = p.trim(); if let Some(h) = p.strip_prefix("0x") { i64::from_str_radix(h, 16).ok() } else { p.parse().ok().or_else(|| v.iter().find(|x| x.0 == p).map(|x| x.1)) } }).sum()
        };
        if let Some(e) = val { match valor(e, &v) { Some(n) => sig = n, None => { eprintln!("{n}: no se entiende {x}"); continue } } }
        v.push((k.to_string(), sig));
        sig += 1;
    }
    v
}
