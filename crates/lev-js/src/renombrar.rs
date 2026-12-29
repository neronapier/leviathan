//! Cambia nombres en JavaScript ya escrito, siguiendo los ámbitos del lenguaje.
//!
//! De una variable se sabe con certeza cada uso. De un miembro no: `a.x` puede ser de cualquier objeto, así que `x` cambia en
//! todos a la vez, y no se toca si puede ser de una biblioteca o del propio lenguaje.
use lev_comun::grafo::renombrar::{aplicar, de_local, Cambio, Pedidos, Rechazos};
use lev_comun::grafo::{escrito::Variable, renombrar::local, Clase, Nodo, Obra, NADA};
use lev_comun::Archivo;
use oxc::allocator::Allocator;
use oxc::ast::ast::*;
use oxc::ast_visit::{walk, Visit};
use oxc::semantic::{ScopeFlags, ScopeId, Scoping};
use oxc::span::{GetSpan, SourceType, Span};
use rustc_hash::{FxHashMap, FxHashSet};

/// Miembros de los objetos del lenguaje, del navegador y de Node que los programas también definen.
const DEL_LENGUAJE: &[&str] = &[
    "constructor", "prototype", "__proto__", "length", "name", "message", "stack", "cause", "arguments", "caller", "toString", "toLocaleString", "valueOf", "toJSON", "then", "catch", "finally", "next", "return", "throw", "done", "value", "raw", "index", "input",
    "groups", "get", "set", "has", "add", "delete", "clear", "size", "keys", "values", "entries", "forEach", "map", "filter", "reduce", "reduceRight", "some", "every", "find", "findIndex", "findLast", "findLastIndex", "indexOf", "lastIndexOf",
    "includes", "join", "split", "slice", "splice", "concat", "push", "pop", "shift", "unshift", "sort", "reverse", "fill", "flat", "flatMap", "at", "with", "from", "of", "isArray", "assign", "create", "freeze", "is", "apply", "call", "bind",
    "charAt", "charCodeAt", "codePointAt", "startsWith", "endsWith", "repeat", "replace", "replaceAll", "match", "matchAll", "search", "test", "exec", "source", "flags", "lastIndex", "trim", "trimStart", "trimEnd", "padStart", "padEnd", "substring",
    "substr", "toUpperCase", "toLowerCase", "toFixed", "toPrecision", "normalize", "localeCompare", "parse", "stringify", "log", "error", "warn", "info", "debug", "abs", "floor", "ceil", "round", "max", "min", "random", "sqrt", "pow", "now", "getTime",
    "on", "once", "off", "emit", "write", "end", "read", "close", "open", "pipe", "data", "type", "target", "currentTarget", "preventDefault", "stopPropagation", "addEventListener", "removeEventListener", "dispatchEvent", "handleEvent", "id",
    "className", "classList", "style", "innerHTML", "textContent", "innerText", "children", "childNodes", "parentNode", "firstChild", "lastChild", "nextSibling", "appendChild", "removeChild", "querySelector", "href", "src", "checked", "disabled", "title",
    "width", "height", "top", "left", "right", "bottom", "x", "y", "key", "code", "status", "headers", "body", "method", "url", "ok", "json", "text", "send", "abort", "exports", "default", "enumerable", "configurable", "writable", "buffer", "byteLength",
    "byteOffset", "subarray", "resolve", "reject", "all", "race", "any", "location", "document", "window", "self", "globalThis", "process", "env", "argv", "connectedCallback", "disconnectedCallback", "attributeChangedCallback", "observedAttributes",
    "render", "props", "state", "setState", "refs", "context", "componentDidMount", "componentDidUpdate", "componentWillUnmount", "shouldComponentUpdate", "getDerivedStateFromProps", "defaultProps", "displayName", "species", "iterator", "asyncIterator",
];
const NO_VALE: &[&str] = &["eval", "arguments", "let", "static", "yield", "await", "undefined", "NaN", "Infinity", "require", "exports", "module", "this", "globalThis"];

/// Una aparición de un nombre en el texto.
enum Que {
    Simbolo(u32),
    /// Se usa sin que nadie lo declare en el archivo.
    Suelto(String),
    Miembro(String),
    /// `a["x"]`, `{"x": 1}`: la comilla con que se escribe.
    MiembroEscrito(String),
    /// `{x}`: el miembro `x` y la variable `x` a la vez.
    Junto(String, Option<u32>),
    /// `import {x} from …`: el nombre de fuera y la variable.
    Importa(String, u32, bool),
    /// `import {x as y} from …`: el nombre de fuera.
    Pide(String),
    /// `export {x}`.
    Entrega(String, u32),
}
struct Simbolo {
    nombre: String,
    ambito: u32,
    linea: u32,
    pos: u32,
    /// `export const x`, `export function x`.
    exportado: bool,
    /// Parámetro de un constructor que además declara un campo.
    doble: bool,
}
/// Lo que hace falta saber de un archivo.
struct Hoja {
    donde: Vec<(Span, Que)>,
    simbolos: Vec<Simbolo>,
    /// Uso de cada nombre: (símbolo o nada, ámbito).
    usos: FxHashMap<String, Vec<(Option<u32>, u32)>>,
    ambitos: Vec<u32>,
    /// Funciones con nombre: por dónde van y en qué línea dice el grafo que empiezan.
    funciones: Vec<(Span, u32)>,
    /// Módulos que pide, según el sitio de su `import`.
    pide: Vec<(Span, String)>,
    /// `eval` o `with`: el texto decide al ejecutarse a qué se refiere un nombre.
    opaco: bool,
    textos: FxHashSet<String>,
}
struct Ojo<'s> {
    s: &'s Scoping,
    lineas: Vec<u32>,
    h: Hoja,
}
impl Ojo<'_> {
    fn linea(&self, p: u32) -> u32 {
        self.lineas.partition_point(|x| *x <= p) as u32
    }
    fn de(&self, x: &IdentifierReference) -> Option<u32> {
        x.reference_id.get().and_then(|r| self.s.get_reference(r).symbol_id()).map(|s| s.index() as u32)
    }
    fn pon(&mut self, s: Span, q: Que) {
        self.h.donde.push((s, q))
    }
}
fn nombre(n: &ModuleExportName) -> Option<String> {
    match n { ModuleExportName::IdentifierName(x) => Some(x.name.to_string()), ModuleExportName::IdentifierReference(x) => Some(x.name.to_string()), _ => None }
}
impl<'a> Visit<'a> for Ojo<'_> {
    fn visit_identifier_reference(&mut self, x: &IdentifierReference<'a>) {
        let q = self.de(x).map_or_else(|| Que::Suelto(x.name.to_string()), Que::Simbolo);
        if x.name == "eval" { self.h.opaco = true }
        self.pon(x.span, q)
    }
    fn visit_binding_identifier(&mut self, x: &BindingIdentifier<'a>) {
        if let Some(s) = x.symbol_id.get() { self.pon(x.span, Que::Simbolo(s.index() as u32)) }
    }
    fn visit_identifier_name(&mut self, x: &IdentifierName<'a>) {
        self.pon(x.span, Que::Miembro(x.name.to_string()))
    }
    fn visit_private_identifier(&mut self, x: &PrivateIdentifier<'a>) {
        self.pon(x.span, Que::Miembro(format!("#{}", x.name)))
    }
    fn visit_jsx_identifier(&mut self, x: &JSXIdentifier<'a>) {
        self.pon(x.span, Que::Miembro(x.name.to_string()))
    }
    fn visit_jsx_element_name(&mut self, x: &JSXElementName<'a>) {
        if !matches!(x, JSXElementName::Identifier(_)) { walk::walk_jsx_element_name(self, x) }
    }
    fn visit_with_statement(&mut self, w: &WithStatement<'a>) {
        self.h.opaco = true;
        walk::walk_with_statement(self, w)
    }
    fn visit_string_literal(&mut self, x: &StringLiteral<'a>) {
        if let Some(t) = x.value.as_str().filter(|t| t.len() < 200) { self.h.textos.insert(t.into()); }
    }
    fn visit_property_key(&mut self, k: &PropertyKey<'a>) {
        match k { PropertyKey::StringLiteral(x) => if let Some(t) = x.value.as_str() { self.pon(x.span, Que::MiembroEscrito(t.into())) }, k => walk::walk_property_key(self, k) }
    }
    fn visit_computed_member_expression(&mut self, m: &ComputedMemberExpression<'a>) {
        self.visit_expression(&m.object);
        match &m.expression { Expression::StringLiteral(x) => if let Some(t) = x.value.as_str() { self.pon(x.span, Que::MiembroEscrito(t.into())) }, e => self.visit_expression(e) }
    }
    fn visit_object_property(&mut self, p: &ObjectProperty<'a>) {
        if let (true, Expression::Identifier(x)) = (p.shorthand, &p.value) { let s = self.de(x); return self.pon(x.span, Que::Junto(x.name.to_string(), s)) }
        walk::walk_object_property(self, p)
    }
    fn visit_object_method_property(&mut self, p: &ObjectMethodProperty<'a>) {
        let l = self.linea(p.span.start);
        self.h.funciones.push((p.span, l));
        walk::walk_object_method_property(self, p)
    }
    fn visit_method_definition(&mut self, p: &MethodDefinition<'a>) {
        let l = self.linea(p.span.start);
        self.h.funciones.push((p.span, l));
        walk::walk_method_definition(self, p)
    }
    fn visit_binding_property(&mut self, p: &BindingProperty<'a>) {
        if !p.shorthand { return walk::walk_binding_property(self, p) }
        let x = match &p.value { BindingPattern::BindingIdentifier(x) => x, BindingPattern::AssignmentPattern(a) => { self.visit_expression(&a.right); match &a.left { BindingPattern::BindingIdentifier(x) => x, _ => return } } _ => return };
        self.pon(x.span, Que::Junto(x.name.to_string(), x.symbol_id.get().map(|s| s.index() as u32)))
    }
    fn visit_assignment_target_property_identifier(&mut self, p: &AssignmentTargetPropertyIdentifier<'a>) {
        let s = self.de(&p.binding);
        self.pon(p.binding.span, Que::Junto(p.binding.name.to_string(), s));
        if let Some(e) = &p.init { self.visit_expression(e) }
    }
    fn visit_import_declaration(&mut self, d: &ImportDeclaration<'a>) {
        if let Some(m) = d.source.value.as_str() { self.h.pide.push((d.span, m.into())) }
        for e in d.specifiers.iter().flatten() {
            match e {
                ImportDeclarationSpecifier::ImportSpecifier(i) => {
                    let (Some(n), Some(s)) = (nombre(&i.imported), i.local.symbol_id.get()) else { self.visit_binding_identifier(&i.local); continue };
                    let junto = i.imported.span().start == i.local.span.start;
                    self.pon(i.local.span, Que::Importa(n.clone(), s.index() as u32, junto));
                    if !junto { self.pon(i.imported.span(), Que::Pide(n)) }
                }
                e => walk::walk_import_declaration_specifier(self, e),
            }
        }
    }
    fn visit_export_from_declaration(&mut self, d: &ExportFromDeclaration<'a>) {
        // `export {x} from …`: solo el nombre de fuera; el que da este archivo no cambia.
        if let Some(m) = d.source.value.as_str() { self.h.pide.push((d.span, m.into())) }
    }
    fn visit_export_specifier(&mut self, e: &ExportSpecifier<'a>) {
        if let ModuleExportName::IdentifierReference(x) = &e.local && let Some(s) = self.de(x) {
            if e.exported.span().start == x.span.start { self.pon(x.span, Que::Entrega(x.name.to_string(), s)) } else { self.pon(x.span, Que::Simbolo(s)) }
        }
    }
    fn visit_export_declaration(&mut self, d: &ExportDeclaration<'a>) {
        let v: Vec<u32> = match &d.declaration {
            Declaration::VariableDeclaration(v) => v.declarations.iter().flat_map(|d| d.id.get_binding_identifiers()).filter_map(|x| x.symbol_id.get()).map(|s| s.index() as u32).collect(),
            Declaration::FunctionDeclaration(f) => f.id.iter().filter_map(|x| x.symbol_id.get()).map(|s| s.index() as u32).collect(),
            Declaration::ClassDeclaration(c) => c.id.iter().filter_map(|x| x.symbol_id.get()).map(|s| s.index() as u32).collect(),
            _ => vec![],
        };
        for s in v { if let Some(x) = self.h.simbolos.get_mut(s as usize) { x.exportado = true } }
        walk::walk_export_declaration(self, d)
    }
    fn visit_formal_parameter(&mut self, p: &FormalParameter<'a>) {
        if p.accessibility.is_some() || p.readonly {
            for x in p.pattern.get_binding_identifiers() { if let Some(s) = x.symbol_id.get() && let Some(s) = self.h.simbolos.get_mut(s.index()) { s.doble = true } }
        }
        walk::walk_formal_parameter(self, p)
    }
    fn visit_function(&mut self, f: &Function<'a>, g: ScopeFlags) {
        let l = self.linea(f.span.start);
        self.h.funciones.push((f.span, l));
        walk::walk_function(self, f, g)
    }
    fn visit_arrow_function_expression(&mut self, f: &ArrowFunctionExpression<'a>) {
        let l = self.linea(f.span.start);
        self.h.funciones.push((f.span, l));
        walk::walk_arrow_function_expression(self, f)
    }
}
fn mirar(a: &Archivo) -> Result<Hoja, String> {
    let m = Allocator::default();
    let p = crate::analizar_tipo(&m, &a.texto, SourceType::from_path(&a.ruta).ok())?;
    let s = crate::alcances(&p);
    let lineas: Vec<u32> = std::iter::once(0).chain(a.texto.bytes().enumerate().filter(|x| x.1 == b'\n').map(|x| x.0 as u32 + 1)).collect();
    let en = |p: u32| lineas.partition_point(|x| *x <= p) as u32;
    let mut usos: FxHashMap<String, Vec<(Option<u32>, u32)>> = FxHashMap::default();
    let simbolos = s.symbol_ids().map(|x| {
        let (n, sp) = (s.symbol_name(x).to_string(), s.symbol_span(x));
        let v = usos.entry(n.clone()).or_default();
        for r in s.get_resolved_references(x) { v.push((Some(x.index() as u32), r.scope_id().index() as u32)) }
        Simbolo { nombre: n, ambito: s.symbol_scope_id(x).index() as u32, linea: en(sp.start), pos: sp.start, exportado: false, doble: false }
    }).collect();
    for (n, v) in s.root_unresolved_references() { usos.entry(n.to_string()).or_default().extend(v.iter().map(|r| (None, s.get_reference(*r).scope_id().index() as u32))) }
    let ambitos = (0..s.scopes_len()).map(|k| s.scope_parent_id(ScopeId::from_usize(k)).map_or(NADA, |p| p.index() as u32)).collect();
    let mut o = Ojo { s: &s, lineas, h: Hoja { donde: vec![], simbolos, usos, ambitos, funciones: vec![], pide: vec![], opaco: false, textos: FxHashSet::default() } };
    o.visit_program(&p);
    Ok(o.h)
}
impl Hoja {
    /// ¿Está el ámbito `k` dentro de `a`, o es él?
    fn dentro(&self, mut k: u32, a: u32) -> bool {
        while k != NADA { if k == a { return true } k = self.ambitos.get(k as usize).copied().unwrap_or(NADA) }
        false
    }
}

/// Cambia los nombres pedidos en estos archivos y en su grafo. Devuelve lo que no se ha podido cambiar y lo que conviene saber.
pub fn renombrar(v: &mut [Archivo], o: &mut Obra, pedidos: &Pedidos) -> (Rechazos, Vec<String>) {
    if pedidos.is_empty() { return Default::default() }
    match crate::HILOS.ejecutar(|| hacer(v, o, pedidos)) { Ok(r) => r, Err(e) => (pedidos.keys().map(|k| (k.clone(), e.clone())).collect(), vec![]) }
}
fn hacer(v: &mut [Archivo], o: &mut Obra, pedidos: &Pedidos) -> (Rechazos, Vec<String>) {
    use rayon::prelude::*;
    let (mut no, mut notas): (Rechazos, Vec<String>) = Default::default();
    let hojas: Vec<Option<Hoja>> = v.par_iter().map(|a| crate::relaciones::es(&a.ruta).then(|| mirar(a).ok()).flatten()).collect();
    let padres = o.padres();
    let de_ruta: FxHashMap<&str, usize> = v.iter().enumerate().map(|(k, a)| (a.ruta.as_str(), k)).collect();
    let hoja = |n: u32| { let a = o.ver(o.ver(n)?.archivo)?; let k = *de_ruta.get(a.nombre.as_str())?; Some((k, hojas[k].as_ref()?)) };
    // Miembros que hay en el programa, y los que son de fuera.
    let mut miembros: FxHashSet<&str> = FxHashSet::default();
    for h in hojas.iter().flatten() { for (_, q) in &h.donde { if let Que::Miembro(n) | Que::MiembroEscrito(n) | Que::Junto(n, _) = q { miembros.insert(n); } } }
    let ajenos: FxHashSet<&str> = o.nodos().iter().filter(|n| n.clase == Clase::Importacion).filter_map(|n| n.nombre.rsplit_once('.')).map(|x| x.1).collect();

    let mut sims: FxHashMap<(usize, u32), String> = FxHashMap::default();
    let mut sueltos: FxHashMap<String, String> = FxHashMap::default();
    let mut mie: FxHashMap<String, String> = FxHashMap::default();
    let mut nombres: Vec<(u32, String)> = vec![];
    for (id, nuevo) in pedidos {
        let mut fuera = |m: &str| no.push((id.clone(), m.to_string()));
        let sin = nuevo.strip_prefix('#').unwrap_or(nuevo);
        if !oxc::syntax::identifier::is_identifier_name(sin) || oxc::syntax::keyword::is_reserved_keyword(sin) || NO_VALE.contains(&sin) { fuera(&format!("«{nuevo}» no sirve como nombre en JavaScript")); continue }
        // Qué se pide: variables de un archivo, o un miembro.
        let mut pide: Vec<(usize, u32)> = vec![];
        let mut miembro = None;
        let mut nodo = NADA;
        if let Some((f, n)) = de_local(id) {
            let Some((k, h, l)) = o.hay(f).and_then(|k| Some((k, hoja(k)?, o.ver(k)?.linea))).map(|(_, (k, h), l)| (k, h, l)) else { fuera("la función ya no está"); continue };
            // De la función más corta con nombre propio que la contiene.
            let con_nodo: FxHashSet<u32> = o.nodos().iter().filter(|n| n.clase == Clase::Funcion && o.ver(n.archivo).is_some_and(|a| a.nombre == v[k].ruta)).map(|n| n.linea).collect();
            for (s, x) in h.simbolos.iter().enumerate().filter(|x| x.1.nombre == n) {
                let suya = h.funciones.iter().filter(|f| con_nodo.contains(&f.1) && f.0.start <= x.pos && x.pos < f.0.end).min_by_key(|f| f.0.size());
                if suya.is_some_and(|f| f.1 == l) { pide.push((k, s as u32)) }
            }
            if pide.is_empty() { fuera(&format!("en esa función no hay ninguna variable «{n}»")); continue }
        } else {
            let Some(k) = o.hay(id) else { fuera("ya no está en el programa"); continue };
            let n = &o.nodos()[k as usize];
            nodo = k;
            let corto = n.nombre.rsplit('.').next().unwrap_or("");
            match n.clase {
                Clase::Importacion => { fuera("es de fuera del programa: su nombre lo decide quien lo hizo"); continue }
                Clase::Clase | Clase::Funcion | Clase::Campo | Clase::Dato => {}
                _ => { fuera("en JavaScript se nombran las clases, las funciones, las variables y los campos"); continue }
            }
            if corto == "constructor" { fuera("el constructor se llama así en todas las clases: cambia el nombre de la clase"); continue }
            let en_clase = o.ver(padres[k as usize]).is_some_and(|p| p.clase == Clase::Clase);
            if n.clase == Clase::Campo || en_clase && n.clase == Clase::Funcion { miembro = Some(corto.to_string()) } else {
                let Some((j, h)) = hoja(k) else { fuera("no se puede leer el archivo que lo contiene"); continue };
                let mejor = h.simbolos.iter().enumerate().filter(|x| x.1.nombre == corto && (n.linea == 0 && x.1.ambito == 0 || n.linea > 0 && x.1.linea <= n.linea)).max_by_key(|x| (x.1.linea, std::cmp::Reverse(x.0)));
                match mejor {
                    Some((s, _)) => pide.push((j, s as u32)),
                    None if n.linea == 0 && h.usos.get(corto).is_some_and(|u| u.iter().any(|x| x.0.is_none())) => {
                        // Una variable global que nadie declara: es la misma en todos los archivos.
                        if hojas.iter().flatten().any(|h| h.usos.contains_key(nuevo) || h.opaco) || sueltos.values().any(|x| x == nuevo) { fuera(&format!("ya se usa «{nuevo}»")); continue }
                        sueltos.insert(corto.into(), nuevo.clone());
                        nombres.push((k, nuevo.clone()));
                        continue;
                    }
                    None => miembro = Some(corto.to_string()),
                }
            }
        }
        if let Some(m) = miembro {
            if m.starts_with('#') != nuevo.starts_with('#') { fuera(if m.starts_with('#') { "es privado: el nombre nuevo tiene que empezar por #" } else { "«#» es solo para lo privado" }); continue }
            if DEL_LENGUAJE.contains(&m.as_str()) { fuera(&format!("«{m}» también es un miembro de los objetos del lenguaje: no se sabe qué usos son del programa")); continue }
            if ajenos.contains(m.as_str()) { fuera(&format!("«{m}» también es un miembro de algo de fuera: no se sabe qué usos son del programa")); continue }
            if mie.get(&m).is_some_and(|x| x != nuevo) { fuera(&format!("otros miembros que se llaman «{m}» reciben otro nombre, y no se sabe cuál es cada uno")); continue }
            if !mie.contains_key(&m) && (miembros.contains(nuevo.as_str()) || DEL_LENGUAJE.contains(&sin) || mie.values().any(|x| x == nuevo)) { fuera(&format!("ya hay un miembro «{nuevo}»")); continue }
            if hojas.iter().flatten().any(|h| h.simbolos.iter().any(|s| s.doble && s.nombre == m)) { fuera("es a la vez un parámetro del constructor"); continue }
            if hojas.iter().flatten().any(|h| h.textos.contains(&m)) { notas.push(format!("«{m}» también aparece como texto en el programa: si con él se busca el miembro, habrá que cambiarlo a «{nuevo}»")) }
            mie.insert(m, nuevo.clone());
            continue;
        }
        if nuevo.starts_with('#') { fuera("«#» es solo para lo privado"); continue }
        let mal = pide.iter().find_map(|(k, s)| {
            let h = hojas[*k].as_ref()?;
            let x = &h.simbolos[*s as usize];
            if h.opaco { return Some("el archivo usa eval o with, que buscan los nombres al ejecutarse".to_string()) }
            if x.doble { return Some("es a la vez un campo de la clase".into()) }
            if x.nombre == *nuevo { return None }
            let choca = h.usos.get(nuevo).is_some_and(|u| u.iter().any(|r| h.dentro(r.1, x.ambito)))
                || h.simbolos.iter().any(|t| t.nombre == *nuevo && h.dentro(t.ambito, x.ambito))
                || sims.iter().any(|((j, t), n)| j == k && n == nuevo && { let t = h.simbolos[*t as usize].ambito; h.dentro(t, x.ambito) || h.dentro(x.ambito, t) });
            if choca { return Some(format!("ya hay otro «{nuevo}» en el mismo sitio")) }
            // En un guion corriente, lo de arriba del todo lo ven los demás archivos.
            if x.ambito == 0 && hojas.iter().enumerate().any(|(j, h)| j != *k && h.as_ref().is_some_and(|h| h.usos.get(&x.nombre).is_some_and(|u| u.iter().any(|r| r.0.is_none())))) { return Some("otros archivos lo usan como variable global".into()) }
            None
        });
        if let Some(m) = mal { fuera(&m); continue }
        for p in pide { sims.insert(p, nuevo.clone()); }
        if nodo != NADA { nombres.push((nodo, nuevo.clone())) }
    }
    // Todos los miembros que se llaman igual han cambiado a la vez.
    for (k, n) in o.nodos().iter().enumerate() {
        let en_clase = o.ver(padres[k]).is_some_and(|p| p.clase == Clase::Clase);
        if (n.clase == Clase::Campo || n.clase == Clase::Funcion) && (en_clase || !nombres.iter().any(|x| x.0 == k as u32)) && let Some(x) = n.nombre.rsplit('.').next().and_then(|c| mie.get(c)) {
            if en_clase || hoja(k as u32).is_some_and(|(_, h)| !h.simbolos.iter().any(|s| n.nombre.rsplit('.').next() == Some(&s.nombre) && s.linea <= n.linea)) { nombres.push((k as u32, x.clone())) }
        }
    }
    // Lo que da cada archivo con otro nombre, para quien se lo pida.
    let mut dados: FxHashMap<(usize, &str), &str> = FxHashMap::default();
    for ((k, s), n) in &sims { let x = &hojas[*k].as_ref().unwrap().simbolos[*s as usize]; if x.exportado { dados.insert((*k, &x.nombre), n); } }
    let pedido = |k: usize, s: Span, n: &str| -> Option<&str> {
        let m = &hojas[k].as_ref()?.pide.iter().find(|p| p.0.start <= s.start && s.end <= p.0.end)?.1;
        if dados.is_empty() || !m.starts_with('.') { return None }
        let mut d: Vec<&str> = v[k].ruta.split('/').collect();
        d.pop();
        for p in m.split('/') { match p { "." | "" => {} ".." => { d.pop(); } p => d.push(p) } }
        let r = d.join("/");
        let j = std::iter::once(r.clone()).chain(crate::relaciones::EXT.iter().flat_map(|e| [format!("{r}{e}"), format!("{r}/index{e}")])).find_map(|r| de_ruta.get(r.as_str()))?;
        dados.get(&(*j, n)).copied()
    };
    let textos: Vec<Option<String>> = hojas.par_iter().enumerate().map(|(k, h)| {
        let h = h.as_ref()?;
        let sim = |s: u32| sims.get(&(k, s)).cloned();
        let c: Vec<Cambio> = h.donde.iter().filter_map(|(s, q)| {
            let n = match q {
                Que::Simbolo(x) => sim(*x)?,
                Que::Suelto(n) => sueltos.get(n)?.clone(),
                Que::Miembro(n) => mie.get(n)?.clone(),
                Que::MiembroEscrito(n) => format!("{:?}", mie.get(n)?),
                Que::Junto(n, x) => {
                    let a = mie.get(n).cloned();
                    let b = match x { Some(x) => sim(*x), None => sueltos.get(n).cloned() };
                    if a.is_none() && b.is_none() { return None }
                    let (a, b) = (a.unwrap_or_else(|| n.clone()), b.unwrap_or_else(|| n.clone()));
                    if a == b { a } else { format!("{a}: {b}") }
                }
                Que::Importa(n, x, junto) => {
                    let b = sim(*x);
                    if !junto { b? } else {
                        let a = pedido(k, *s, n);
                        if a.is_none() && b.is_none() { return None }
                        let (a, b) = (a.unwrap_or(n), b.as_deref().unwrap_or(n));
                        if a == b { a.to_string() } else { format!("{a} as {b}") }
                    }
                }
                Que::Pide(n) => pedido(k, *s, n)?.to_string(),
                Que::Entrega(n, x) => format!("{} as {n}", sim(*x)?),
            };
            Some((s.start as usize, s.end as usize, n))
        }).collect();
        (!c.is_empty()).then(|| aplicar(&v[k].texto, c))
    }).collect();
    // Lo que se entrega tiene que poder leerse otra vez.
    for (k, t) in textos.iter().enumerate() {
        let Some(t) = t else { continue };
        let m = Allocator::default();
        if let Err(e) = crate::analizar_tipo(&m, t, SourceType::from_path(&v[k].ruta).ok()) { return (pedidos.keys().map(|i| (i.clone(), format!("el resultado no se puede volver a leer: {e}"))).collect(), vec![]) }
    }
    for (k, t) in textos.into_iter().enumerate() { if let Some(t) = t { v[k].texto = t } }
    if v.len() > 1 && v[0].ruta == "programa.js" && sims.keys().any(|k| k.0 > 0) { notas.push("programa.js, el programa completo, conserva los nombres de las variables que se han cambiado en modulos/".into()) }
    o.poner_nombres(&nombres);
    notas.sort();
    notas.dedup();
    (no, notas)
}

/// Las variables de las funciones de un archivo que se pueden citar para cambiarles el nombre. `nodos`: los del grafo que
/// están en él.
pub fn variables<'a>(a: &Archivo, nodos: impl Iterator<Item = &'a Nodo>) -> Vec<Variable> {
    let de: FxHashMap<u32, &str> = nodos.filter(|n| n.clase == Clase::Funcion && n.linea > 0).map(|n| (n.linea, n.id.as_str())).collect();
    let Ok(Ok(h)) = crate::HILOS.ejecutar(|| mirar(a)) else { return vec![] };
    let mut v: Vec<Variable> = vec![];
    let mut sitio: FxHashMap<(&str, &str), usize> = FxHashMap::default();
    let mut de_sim: Vec<Option<usize>> = vec![None; h.simbolos.len()];
    for (s, x) in h.simbolos.iter().enumerate().filter(|x| x.1.ambito != 0) {
        let Some(f) = h.funciones.iter().filter(|f| de.contains_key(&f.1) && f.0.start <= x.pos && x.pos < f.0.end).min_by_key(|f| f.0.size()).and_then(|f| de.get(&f.1)) else { continue };
        let k = *sitio.entry((f, &x.nombre)).or_insert_with(|| { v.push(Variable { id: local(f, &x.nombre), nombre: x.nombre.clone(), lineas: vec![] }); v.len() - 1 });
        de_sim[s] = Some(k);
    }
    let lineas: Vec<u32> = std::iter::once(0).chain(a.texto.bytes().enumerate().filter(|x| x.1 == b'\n').map(|x| x.0 as u32 + 1)).collect();
    for (p, q) in &h.donde {
        if let Que::Simbolo(s) | Que::Junto(_, Some(s)) | Que::Entrega(_, s) | Que::Importa(_, s, _) = q && let Some(k) = de_sim[*s as usize] { v[k].lineas.push(lineas.partition_point(|x| *x <= p.start) as u32) }
    }
    for x in &mut v { x.lineas.sort_unstable(); x.lineas.dedup() }
    // El nombre de una función de dentro es el de su nodo.
    v.retain(|x| !de.values().any(|i| i.rsplit('.').next() == Some(&x.nombre) && i.strip_suffix(&x.nombre).and_then(|r| r.strip_suffix('.')) == x.id[2..].split('|').next()));
    v
}
