//! Qué define y qué nombra cada parte de un guion. Los ámbitos son los del lenguaje: cada variable tiene su propio nombre
//! interno (`x#12` si hay más de una `x`), así que dos variables que se llaman igual nunca se confunden.
use crate::modulos::clave;
use lev_comun::grafo::dinamico::{resolver, Ambito, Camino, Guion, Hecho, Que, Reglas, SUPER};
use lev_comun::grafo::Obra;
use oxc::ast::ast::*;
use oxc::ast_visit::{walk, Visit};
use oxc::semantic::{ScopeFlags, Scoping, SymbolId};
use rustc_hash::{FxHashMap, FxHashSet};

/// Módulo pedido → archivo que lo contiene, cuando el paquete los numera.
pub type Pide = FxHashMap<String, String>;
pub const EXT: [&str; 8] = [".js", ".mjs", ".cjs", ".jsx", ".ts", ".tsx", ".mts", ".cts"];

pub fn es(ruta: &str) -> bool {
    EXT.iter().any(|e| ruta.ends_with(e))
}
fn sin_ext(r: &str) -> &str {
    let r = EXT.iter().find_map(|e| r.strip_suffix(e)).unwrap_or(r);
    r.strip_suffix("/index").unwrap_or(r)
}

struct Visor<'s> {
    s: &'s Scoping,
    nombres: Vec<String>,
    lineas: Vec<u32>,
    pide: &'s Pide,
    v: Vec<Ambito>,
    k: usize,
    /// Clases, funciones con prototipo y objetos con funciones: nombre interno → ámbito.
    clases: FxHashMap<String, usize>,
    /// Funciones a las que se les añaden métodos en el prototipo.
    viejas: FxHashSet<SymbolId>,
    publica: Vec<(String, Camino)>,
    n: usize,
}

/// `A.prototype.m = …`, `A.prototype = {…}`.
struct Viejas<'s>(&'s Scoping, FxHashSet<SymbolId>);
impl<'a> Visit<'a> for Viejas<'_> {
    fn visit_assignment_expression(&mut self, a: &AssignmentExpression<'a>) {
        if let AssignmentTarget::StaticMemberExpression(m) = &a.left {
            let base = if m.property.name == "prototype" { Some(&m.object) } else if let Expression::StaticMemberExpression(b) = &m.object && b.property.name == "prototype" { Some(&b.object) } else { None };
            if let Some(Expression::Identifier(x)) = base && let Some(s) = x.reference_id.get().and_then(|r| self.0.get_reference(r).symbol_id()) { self.1.insert(s); }
        }
        walk::walk_assignment_expression(self, a);
    }
}

fn funcion<'e, 'a>(e: &'e Expression<'a>) -> bool {
    matches!(e, Expression::FunctionExpression(_) | Expression::ArrowFunctionExpression(_))
}

impl Visor<'_> {
    fn pon(&mut self, h: Hecho) {
        self.v[self.k].hechos.push(h)
    }
    fn linea(&self, s: u32) -> u32 {
        self.lineas.partition_point(|x| *x <= s) as u32
    }
    fn simbolo(&self, x: &IdentifierReference) -> String {
        x.reference_id.get().and_then(|r| self.s.get_reference(r).symbol_id()).map_or_else(|| x.name.to_string(), |s| self.nombres[s.index()].clone())
    }
    fn ligado(&self, x: &BindingIdentifier) -> String {
        x.symbol_id.get().map_or_else(|| x.name.to_string(), |s| self.nombres[s.index()].clone())
    }
    /// Nombre que se ve en el grafo pero que nadie puede escribir para referirse a él.
    fn suelto(&mut self, n: &str) -> String {
        self.n += 1;
        format!("{n}#e{}", self.n)
    }
    fn camino(&self, e: &Expression) -> Option<Camino> {
        let (mut v, mut e) = (vec![], e);
        loop {
            match e {
                Expression::Identifier(x) => { v.push(self.simbolo(x)); break }
                Expression::ThisExpression(_) => { v.push("this".into()); break }
                Expression::Super(_) => { v.push(SUPER.into()); break }
                Expression::StaticMemberExpression(m) => { v.push(m.property.name.to_string()); e = &m.object }
                Expression::PrivateFieldExpression(m) => { v.push(format!("#{}", m.field.name)); e = &m.object }
                Expression::ComputedMemberExpression(m) if matches!(&m.expression, Expression::StringLiteral(_)) => {
                    if let Expression::StringLiteral(s) = &m.expression { v.push(s.value.as_str()?.to_string()) }
                    e = &m.object
                }
                // `(0, modulo.f)()`: lo que dejan los empaquetadores.
                Expression::SequenceExpression(s) if v.is_empty() && s.expressions.len() == 2 && matches!(s.expressions[0], Expression::NumericLiteral(_)) => e = &s.expressions[1],
                Expression::TSNonNullExpression(x) => e = &x.expression,
                Expression::TSAsExpression(x) => e = &x.expression,
                Expression::ChainExpression(c) => match &c.expression {
                    ChainElement::StaticMemberExpression(m) => { v.push(m.property.name.to_string()); e = &m.object }
                    _ if v.is_empty() => return None,
                    _ => { v.push(String::new()); break }
                },
                _ if v.is_empty() => return None,
                _ => { v.push(String::new()); break }
            }
        }
        v.reverse();
        // `A.prototype.m` es `A.m`.
        if v.len() > 1 && self.clases.contains_key(&v[0]) { v.retain(|x| x != "prototype") }
        Some(v)
    }
    /// Recorre lo que se evalúa por debajo de un camino.
    fn debajo<'a>(&mut self, e: &Expression<'a>) {
        match e {
            Expression::Identifier(_) | Expression::ThisExpression(_) | Expression::Super(_) => {}
            Expression::StaticMemberExpression(m) => self.debajo(&m.object),
            Expression::PrivateFieldExpression(m) => self.debajo(&m.object),
            Expression::ComputedMemberExpression(m) if matches!(&m.expression, Expression::StringLiteral(_)) => self.debajo(&m.object),
            Expression::SequenceExpression(s) if s.expressions.len() == 2 && matches!(s.expressions[0], Expression::NumericLiteral(_)) => self.debajo(&s.expressions[1]),
            Expression::TSNonNullExpression(x) => self.debajo(&x.expression),
            Expression::TSAsExpression(x) => self.debajo(&x.expression),
            Expression::ChainExpression(c) => match &c.expression { ChainElement::StaticMemberExpression(m) => self.debajo(&m.object), _ => walk::walk_chain_expression(self, c) },
            e => self.visit_expression(e),
        }
    }
    fn modulo(&self, m: &str) -> String {
        if let Some(r) = self.pide.get(m) { return sin_ext(r).into() }
        if m.starts_with('.') { sin_ext(m).into() } else { m.into() }
    }
    /// `require("x")`, `__webpack_require__(12)`.
    fn pedido(&self, e: &Expression) -> Option<String> {
        let Expression::CallExpression(c) = e else { return None };
        let Expression::Identifier(f) = &c.callee else { return None };
        // Los nombres repetidos llevan detrás su número, pero estos dos no los declara el módulo.
        if !(matches!(self.simbolo(f).as_str(), "require" | "__webpack_require__")) { return None }
        match &c.arguments[..] {
            [Argument::StringLiteral(s)] => Some(self.modulo(s.value.as_str()?)),
            [Argument::NumericLiteral(n)] => Some(self.modulo(&n.value.to_string())),
            _ => None,
        }
    }
    fn abre(&mut self, que: Que, nombre: String, padre: usize, linea: u32, yo: bool, flecha: bool) -> usize {
        let k = self.v.len();
        // Una función corriente tiene su propio `this`, del que no se sabe nada.
        let locales = if yo || flecha || que == Que::Clase { vec![] } else { vec!["this".into()] };
        self.v.push(Ambito { que, nombre, linea, padre, yo: yo.then(|| "this".into()), locales, ..Default::default() });
        std::mem::replace(&mut self.k, k)
    }
    fn cuerpo<'a>(&mut self, f: &Function<'a>, que: Que, nombre: String, padre: usize, yo: bool, linea: u32) {
        let antes = self.abre(que, nombre.clone(), padre, linea, yo, false);
        // El nombre de una expresión solo se ve desde dentro.
        if f.r#type == FunctionType::FunctionExpression && let Some(id) = &f.id {
            let n = self.ligado(id);
            if n != nombre { self.v[self.k].locales.push(n.clone()); if que == Que::Funcion && !yo { self.pon(Hecho::Ata(vec![n], vec![nombre], false)) } }
        }
        self.visit_formal_parameters(&f.params);
        if let Some(b) = &f.body { self.visit_function_body(b) }
        self.k = antes;
    }
    /// Una función o una clase a la que se le da nombre al asignarla.
    fn llamada<'a>(&mut self, e: &Expression<'a>, nombre: String, padre: usize, yo: bool) -> bool {
        let l = self.linea(oxc::span::GetSpan::span(e).start);
        match e {
            Expression::FunctionExpression(f) => self.cuerpo(f, Que::Funcion, nombre, padre, yo, l),
            Expression::ArrowFunctionExpression(f) => {
                let antes = self.abre(Que::Funcion, nombre, padre, l, false, true);
                walk::walk_arrow_function_expression(self, f);
                self.k = antes;
            }
            Expression::ClassExpression(c) => self.clase(c, nombre, l),
            _ => return false,
        }
        true
    }
    fn clase<'a>(&mut self, c: &Class<'a>, nombre: String, linea: u32) {
        c.decorators.iter().for_each(|d| self.visit_decorator(d));
        let hereda = c.heritage.as_ref().map(|h| &h.expression);
        let base = hereda.and_then(|b| self.camino(b));
        if let (Some(b), None) = (hereda, &base) { self.visit_expression(b) }
        let padre = self.k;
        let antes = self.abre(Que::Clase, nombre.clone(), padre, linea, false, false);
        let k = self.k;
        self.v[k].bases = base.into_iter().collect();
        self.clases.insert(nombre.clone(), k);
        if let Some(id) = &c.id { let n = self.ligado(id); self.clases.insert(n.clone(), k); if n != nombre { self.k = padre; self.pon(Hecho::Ata(vec![n], vec![nombre], false)); self.k = k } }
        for e in &c.body.body {
            match e {
                ClassElement::MethodDefinition(m) => {
                    m.decorators.iter().for_each(|d| self.visit_decorator(d));
                    let l = self.linea(m.span.start);
                    match nombre_de(&m.key) {
                        Some(n) => self.cuerpo(&m.value, Que::Funcion, n, k, true, l),
                        None => { self.visit_property_key(&m.key); self.cuerpo(&m.value, Que::Anonima, String::new(), k, true, l) }
                    }
                }
                ClassElement::PropertyDefinition(p) => {
                    p.decorators.iter().for_each(|d| self.visit_decorator(d));
                    match (nombre_de(&p.key), &p.value) {
                        (Some(n), Some(v)) if self.llamada(v, n.clone(), k, false) => {}
                        (n, v) => { if let Some(n) = n { self.pon(Hecho::Escribe(vec![n])) } if let Some(v) = v { self.visit_expression(v) } }
                    }
                }
                ClassElement::StaticBlock(b) => walk::walk_static_block(self, b),
                ClassElement::AccessorProperty(p) => if let Some(v) = &p.value { self.visit_expression(v) },
                ClassElement::TSIndexSignature(_) => {}
            }
        }
        self.k = antes;
    }
    /// Un objeto con funciones: hace de clase con un solo objeto.
    fn objeto<'a>(&mut self, o: &ObjectExpression<'a>, t: Option<(usize, &str)>) {
        for p in &o.properties {
            match p {
                ObjectPropertyKind::SpreadProperty(s) => self.visit_expression(&s.argument),
                ObjectPropertyKind::MethodProperty(m) => {
                    let l = self.linea(m.span.start);
                    match (clave(&m.key), t) {
                        (Some(n), Some((t, _))) => self.cuerpo(&m.value, Que::Funcion, n, t, true, l),
                        (Some(n), None) => { let n = self.suelto(&n); let k = self.k; self.cuerpo(&m.value, Que::Funcion, n.clone(), k, false, l); self.pon(Hecho::Lee(vec![n])) }
                        _ => { self.visit_property_key(&m.key); let k = self.k; self.cuerpo(&m.value, Que::Anonima, String::new(), k, false, l) }
                    }
                }
                ObjectPropertyKind::ObjectProperty(p) => match (clave(&p.key), t) {
                    (Some(n), Some((k, de))) => if !(funcion(&p.value) && self.llamada(&p.value, n.clone(), k, true)) { self.pon(Hecho::Escribe(vec![de.into(), n])); self.visit_expression(&p.value) },
                    (Some(n), None) if funcion(&p.value) => { let n = self.suelto(&n); let k = self.k; self.llamada(&p.value, n.clone(), k, false); self.pon(Hecho::Lee(vec![n])) }
                    (n, _) => { if n.is_none() { self.visit_property_key(&p.key) } self.visit_expression(&p.value) }
                },
            }
        }
    }
    /// Lo que recibe una variable o un campo.
    fn asigna<'a>(&mut self, c: Camino, e: &Expression<'a>, declara: bool) {
        let k = self.k;
        if let [n] = &c[..] {
            if let Some(m) = self.pedido(e) { return self.pon(Hecho::Importa { modulo: m, nombre: None, como: Some(n.clone()) }) }
            if let Expression::StaticMemberExpression(m) = e && let Some(x) = self.pedido(&m.object) { return self.pon(Hecho::Importa { modulo: x, nombre: Some(m.property.name.to_string()), como: Some(n.clone()) }) }
            if self.llamada(e, n.clone(), k, false) { return }
            if let Expression::ObjectExpression(o) = e && declara && o.properties.iter().any(|p| match p { ObjectPropertyKind::MethodProperty(_) => true, ObjectPropertyKind::ObjectProperty(p) => funcion(&p.value), _ => false }) {
                let l = self.linea(o.span.start);
                self.k = self.abre(Que::Clase, n.clone(), k, l, false, false);
                let t = self.v.len() - 1;
                self.clases.insert(n.clone(), t);
                let n = n.clone();
                return self.objeto(o, Some((t, &n)));
            }
        }
        // `A.m = function`, `A.prototype.m = function`.
        if let ([a, m], true) = (&c[..], funcion(e)) && let Some(t) = self.clases.get(a).copied() && self.v[t].padre == k {
            self.llamada(e, m.clone(), t, true);
            return;
        }
        if let ([a], Expression::ObjectExpression(o)) = (&c[..], e) && let Some(t) = self.clases.get(a).copied() && self.v[t].padre == k { return self.objeto(o, Some((t, &a.clone()))) }
        let v = match e { Expression::NewExpression(n) => self.camino(&n.callee).map(|c| (c, true)), _ => self.camino(e).map(|c| (c, false)) };
        // En `x.m = function` la función se conoce por `m`.
        if funcion(e) && let Some(m) = c.last().filter(|m| !m.is_empty() && c.len() > 1) {
            let n = self.suelto(m);
            self.llamada(e, n.clone(), k, false);
            self.pon(Hecho::Escribe(c));
            return self.pon(Hecho::Lee(vec![n]));
        }
        self.visit_expression(e);
        self.pon(match v { Some((v, l)) if c.len() == 1 && v != c => Hecho::Ata(c, v, l), _ => Hecho::Escribe(c) })
    }
    /// `exports.n = …`; sin nombre, `module.exports = …`.
    fn da<'a>(&mut self, n: &str, e: &Expression<'a>) {
        if let Some(c) = self.camino(e) { self.publica.push((n.into(), c)); return self.debajo(e) }
        if let (Expression::ObjectExpression(o), true) = (e, n.is_empty()) {
            for p in &o.properties {
                match p {
                    ObjectPropertyKind::ObjectProperty(p) if clave(&p.key).is_some() => { let n = clave(&p.key).unwrap_or_default(); self.da(&n, &p.value) }
                    ObjectPropertyKind::MethodProperty(m) if clave(&m.key).is_some() => {
                        let n = clave(&m.key).unwrap_or_default();
                        let (i, l) = (self.suelto(&n), self.linea(m.span.start));
                        self.cuerpo(&m.value, Que::Funcion, i.clone(), 0, false, l);
                        self.publica.push((n, vec![i]))
                    }
                    p => self.visit_object_property_kind(p),
                }
            }
            return;
        }
        if funcion(e) || matches!(e, Expression::ClassExpression(_)) {
            let suyo = match e { Expression::FunctionExpression(f) => f.id.as_ref(), Expression::ClassExpression(c) => c.id.as_ref(), _ => None }.map(|i| i.name.to_string());
            let i = self.suelto(suyo.as_deref().unwrap_or(if n.is_empty() { "exports" } else { n }));
            self.llamada(e, i.clone(), 0, false);
            return self.publica.push((n.into(), vec![i]));
        }
        self.visit_expression(e)
    }
    fn publicado(&self, c: &[String]) -> Option<String> {
        match c {
            [m, e] if m == "module" && e == "exports" => Some(String::new()),
            [m, e, n] if m == "module" && e == "exports" => Some(n.clone()),
            [e, n] if e == "exports" => Some(n.clone()),
            _ => None,
        }
    }
    fn destino<'a>(&mut self, e: &AssignmentTarget<'a>) -> Option<Camino> {
        let v = match e {
            AssignmentTarget::AssignmentTargetIdentifier(x) => return Some(vec![self.simbolo(x)]),
            AssignmentTarget::StaticMemberExpression(m) => (&m.object, m.property.name.to_string()),
            AssignmentTarget::PrivateFieldExpression(m) => (&m.object, format!("#{}", m.field.name)),
            AssignmentTarget::ComputedMemberExpression(m) if matches!(&m.expression, Expression::StringLiteral(_)) => { let Expression::StringLiteral(s) = &m.expression else { return None }; (&m.object, s.value.as_str()?.to_string()) }
            _ => return None,
        };
        self.debajo(v.0);
        let mut c = self.camino(v.0).unwrap_or_else(|| vec![String::new()]);
        c.push(v.1);
        if self.clases.contains_key(&c[0]) { c.retain(|x| x != "prototype") }
        Some(c)
    }
}
fn nombre_de(k: &PropertyKey) -> Option<String> {
    if let PropertyKey::PrivateIdentifier(x) = k { Some(format!("#{}", x.name)) } else { clave(k) }
}
fn dicho(n: &ModuleExportName) -> String {
    match n { ModuleExportName::IdentifierName(x) => x.name.to_string(), ModuleExportName::IdentifierReference(x) => x.name.to_string(), ModuleExportName::StringLiteral(x) => x.value.as_str().unwrap_or_default().into() }
}

impl<'a> Visit<'a> for Visor<'_> {
    fn visit_function(&mut self, f: &Function<'a>, _: ScopeFlags) {
        let (k, l) = (self.k, self.linea(f.span.start));
        let Some(id) = &f.id else { return self.cuerpo(f, Que::Anonima, String::new(), k, false, l) };
        let n = self.ligado(id);
        if f.r#type == FunctionType::FunctionDeclaration && id.symbol_id.get().is_some_and(|s| self.viejas.contains(&s)) {
            // Una función que hace de clase: ella misma es el constructor.
            let antes = self.abre(Que::Clase, n.clone(), k, l, false, false);
            let t = self.k;
            self.k = antes;
            self.clases.insert(n, t);
            return self.cuerpo(f, Que::Funcion, "constructor".into(), t, true, l);
        }
        self.cuerpo(f, if f.body.is_some() { Que::Funcion } else { Que::Anonima }, n, k, false, l)
    }
    fn visit_arrow_function_expression(&mut self, f: &ArrowFunctionExpression<'a>) {
        let k = self.k;
        let antes = self.abre(Que::Anonima, String::new(), k, 0, false, true);
        walk::walk_arrow_function_expression(self, f);
        self.k = antes;
    }
    fn visit_class(&mut self, c: &Class<'a>) {
        let l = self.linea(c.span.start);
        let n = match &c.id { Some(id) => self.ligado(id), None => self.suelto("clase") };
        self.clase(c, n, l)
    }
    fn visit_object_expression(&mut self, o: &ObjectExpression<'a>) {
        self.objeto(o, None)
    }
    fn visit_binding_identifier(&mut self, x: &BindingIdentifier<'a>) {
        let n = self.ligado(x);
        self.v[self.k].locales.push(n)
    }
    fn visit_variable_declarator(&mut self, d: &VariableDeclarator<'a>) {
        match (&d.id, &d.init) {
            (BindingPattern::BindingIdentifier(x), Some(e)) => {
                let n = self.ligado(x);
                self.visit_binding_identifier(x);
                // Lo que se declara aquí es de aquí, salvo que sea la función a la que se le ponen métodos.
                if x.symbol_id.get().is_some_and(|s| self.viejas.contains(&s)) && let Expression::FunctionExpression(f) = e {
                    let (k, l) = (self.k, self.linea(d.span.start));
                    let antes = self.abre(Que::Clase, n.clone(), k, l, false, false);
                    let t = self.k;
                    self.k = antes;
                    self.clases.insert(n, t);
                    return self.cuerpo(f, Que::Funcion, "constructor".into(), t, true, l);
                }
                self.asigna(vec![n], e, true)
            }
            (BindingPattern::ObjectPattern(o), Some(e)) if self.pedido(e).is_some() => {
                let m = self.pedido(e).unwrap_or_default();
                for p in &o.properties {
                    match (clave(&p.key), &p.value) {
                        (Some(n), BindingPattern::BindingIdentifier(x)) => { let como = self.ligado(x); self.pon(Hecho::Importa { modulo: m.clone(), nombre: Some(n), como: Some(como) }) }
                        (_, v) => self.visit_binding_pattern(v),
                    }
                }
                self.pon(Hecho::Importa { modulo: m, nombre: None, como: None })
            }
            _ => walk::walk_variable_declarator(self, d),
        }
    }
    fn visit_assignment_expression(&mut self, a: &AssignmentExpression<'a>) {
        let Some(c) = self.destino(&a.left) else { return walk::walk_assignment_expression(self, a) };
        if a.operator != AssignmentOperator::Assign {
            self.pon(Hecho::Lee(c.clone()));
            self.visit_expression(&a.right);
            return self.pon(Hecho::Escribe(c));
        }
        if let Some(n) = self.publicado(&c) { return if self.v[self.k].que != Que::Funcion { self.da(&n, &a.right) } else { self.visit_expression(&a.right) } }
        // `B.prototype = Object.create(A.prototype)` y `B.prototype = new A()`.
        if let ([b], Some(t)) = (&c[..], self.clases.get(&c[0]).copied()) && matches!(&a.left, AssignmentTarget::StaticMemberExpression(_)) {
            let base = match &a.right {
                Expression::CallExpression(x) if self.camino(&x.callee).is_some_and(|c| c == ["Object", "create"]) => x.arguments.first().and_then(|a| a.as_expression()).and_then(|e| self.camino(e)),
                Expression::NewExpression(x) => self.camino(&x.callee),
                _ => None,
            };
            if let Some(x) = base.filter(|x| x.first() != Some(b)) { self.v[t].bases.push(x); return }
            if let Expression::ObjectExpression(o) = &a.right { let b = b.clone(); return self.objeto(o, Some((t, &b))) }
        }
        self.asigna(c, &a.right, false)
    }
    fn visit_update_expression(&mut self, u: &UpdateExpression<'a>) {
        if let SimpleAssignmentTarget::AssignmentTargetIdentifier(x) = &u.argument { let c = vec![self.simbolo(x)]; self.pon(Hecho::Lee(c.clone())); return self.pon(Hecho::Escribe(c)) }
        if let SimpleAssignmentTarget::StaticMemberExpression(m) = &u.argument {
            self.debajo(&m.object);
            let mut c = self.camino(&m.object).unwrap_or_else(|| vec![String::new()]);
            c.push(m.property.name.to_string());
            self.pon(Hecho::Lee(c.clone()));
            return self.pon(Hecho::Escribe(c));
        }
        walk::walk_update_expression(self, u)
    }
    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        self.llama(c)
    }
    fn visit_new_expression(&mut self, n: &NewExpression<'a>) {
        match self.camino(&n.callee) { Some(x) => { self.pon(Hecho::Llama(x)); self.debajo(&n.callee) } None => self.visit_expression(&n.callee) }
        self.visit_arguments(&n.arguments)
    }
    fn visit_import_expression(&mut self, i: &ImportExpression<'a>) {
        if let Expression::StringLiteral(s) = &i.source { let modulo = self.modulo(s.value.as_str().unwrap_or_default()); return self.pon(Hecho::Importa { modulo, nombre: None, como: None }) }
        self.visit_expression(&i.source)
    }
    fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
        let mut c = self.camino(&m.object).unwrap_or_else(|| vec![String::new()]);
        c.push(m.property.name.to_string());
        if self.clases.contains_key(&c[0]) { c.retain(|x| x != "prototype") }
        self.pon(Hecho::Lee(c));
        self.debajo(&m.object)
    }
    fn visit_private_field_expression(&mut self, m: &PrivateFieldExpression<'a>) {
        let mut c = self.camino(&m.object).unwrap_or_else(|| vec![String::new()]);
        c.push(format!("#{}", m.field.name));
        self.pon(Hecho::Lee(c));
        self.debajo(&m.object)
    }
    fn visit_identifier_reference(&mut self, x: &IdentifierReference<'a>) {
        let n = self.simbolo(x);
        if n != "undefined" { self.pon(Hecho::Lee(vec![n])) }
    }
    fn visit_string_literal(&mut self, s: &StringLiteral<'a>) {
        if let Some(s) = s.value.as_str() { self.pon(Hecho::Texto(s.into())) }
    }
    fn visit_template_element(&mut self, t: &TemplateElement<'a>) {
        if let Some(s) = t.value.cooked.as_ref().and_then(|c| c.as_str()) { self.pon(Hecho::Texto(s.into())) }
    }
    fn visit_directive(&mut self, _: &Directive<'a>) {}
    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
    fn visit_import_declaration(&mut self, i: &ImportDeclaration<'a>) {
        let m = self.modulo(i.source.value.as_str().unwrap_or_default());
        for x in i.specifiers.iter().flatten() {
            let (nombre, l) = match x {
                ImportDeclarationSpecifier::ImportSpecifier(x) => (Some(dicho(&x.imported)), &x.local),
                ImportDeclarationSpecifier::ImportDefaultSpecifier(x) => (Some("default".into()), &x.local),
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(x) => (None, &x.local),
            };
            let como = Some(self.ligado(l));
            self.pon(Hecho::Importa { modulo: m.clone(), nombre, como })
        }
        self.pon(Hecho::Importa { modulo: m, nombre: None, como: None })
    }
    fn visit_export_named_declaration(&mut self, e: &ExportNamedDeclaration<'a>) {
        for x in &e.specifiers {
            let c = match &x.local { ModuleExportName::IdentifierReference(r) => self.simbolo(r), x => dicho(x) };
            self.publica.push((dicho(&x.exported), vec![c]))
        }
    }
    fn visit_export_from_declaration(&mut self, e: &ExportFromDeclaration<'a>) {
        let (modulo, como) = (self.modulo(e.source.value.as_str().unwrap_or_default()), self.suelto("de"));
        self.pon(Hecho::Importa { modulo, nombre: None, como: Some(como.clone()) });
        for x in &e.specifiers { self.publica.push((dicho(&x.exported), vec![como.clone(), dicho(&x.local)])) }
    }
    fn visit_export_all_declaration(&mut self, e: &ExportAllDeclaration<'a>) {
        let modulo = self.modulo(e.source.value.as_str().unwrap_or_default());
        self.pon(Hecho::Importa { modulo, nombre: None, como: None })
    }
    fn visit_export_default_declaration(&mut self, e: &ExportDefaultDeclaration<'a>) {
        let l = self.linea(e.span.start);
        match &e.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => { let n = match &f.id { Some(i) => self.ligado(i), None => self.suelto("default") }; self.cuerpo(f, Que::Funcion, n.clone(), 0, false, l); self.publica.push(("default".into(), vec![n])) }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => { let n = match &c.id { Some(i) => self.ligado(i), None => self.suelto("default") }; self.clase(c, n.clone(), l); self.publica.push(("default".into(), vec![n])) }
            d => if let Some(x) = d.as_expression() { self.da("default", x) },
        }
    }
}
impl Visor<'_> {
    fn llama<'a>(&mut self, c: &CallExpression<'a>) {
        if let Expression::Identifier(f) = &c.callee && matches!(f.name.as_str(), "require" | "__webpack_require__") && let [a] = &c.arguments[..] {
            let m = match a { Argument::StringLiteral(s) => s.value.as_str().map(String::from), Argument::NumericLiteral(n) => Some(n.value.to_string()), _ => None };
            if let Some(m) = m { let modulo = self.modulo(&m); return self.pon(Hecho::Importa { modulo, nombre: None, como: None }) }
        }
        let f = self.camino(&c.callee);
        // `require.d(exports, {a: () => x})`, o de una en una en las versiones viejas.
        if f.as_ref().is_some_and(|f| f.len() == 2 && f[0] == "__webpack_require__" && f[1] == "d") {
            match &c.arguments[..] {
                [_, Argument::StringLiteral(n), v] => if let Some(e) = v.as_expression().and_then(vuelve) && let Some(c) = self.camino(e) { self.publica.push((n.value.as_str().unwrap_or_default().into(), c)) },
                [_, Argument::ObjectExpression(o)] => for p in &o.properties { if let ObjectPropertyKind::ObjectProperty(p) = p && let (Some(n), Some(e)) = (clave(&p.key), vuelve(&p.value)) && let Some(c) = self.camino(e) { self.publica.push((n, c)) } },
                _ => {}
            }
            return;
        }
        match f {
            Some(mut x) => {
                // `f.call(…)` llama a `f`; `super(…)`, al constructor de la base.
                if x.len() > 1 && matches!(x.last().map(|s| &s[..]), Some("call" | "apply")) { x.pop(); }
                if x == [SUPER] { x.push("constructor".into()) }
                self.pon(Hecho::Llama(x));
                self.debajo(&c.callee)
            }
            None => self.visit_expression(&c.callee),
        }
        c.arguments.iter().for_each(|a| self.visit_argument(a))
    }
}
/// `() => x`, `function () { return x }`.
fn vuelve<'e, 'a>(e: &'e Expression<'a>) -> Option<&'e Expression<'a>> {
    let b = match e {
        Expression::ArrowFunctionExpression(f) => match &f.body { ArrowFunctionBody::FunctionBody(b) => b, b => return b.as_expression() },
        Expression::FunctionExpression(f) => f.body.as_ref()?,
        _ => return None,
    };
    match &b.statements[..] { [Statement::ReturnStatement(r)] => r.argument.as_ref(), _ => None }
}

pub fn de(p: &Program, texto: &str, ruta: &str, pide: &Pide) -> Obra {
    let s = crate::alcances(p);
    let mut usados: FxHashSet<String> = s.root_unresolved_references().keys().map(|n| n.to_string()).collect();
    let nombres = s.symbol_ids().map(|x| { let n = s.symbol_name(x); if usados.insert(n.into()) { n.to_string() } else { format!("{n}#{}", x.index()) } }).collect();
    let mut w = Viejas(&s, FxHashSet::default());
    w.visit_program(p);
    let lineas = std::iter::once(0).chain(texto.bytes().enumerate().filter(|x| x.1 == b'\n').map(|x| x.0 as u32 + 1)).collect();
    let mut v = Visor { s: &s, nombres, lineas, pide, v: vec![Ambito { locales: vec!["this".into()], ..Default::default() }], k: 0, clases: FxHashMap::default(), viejas: w.1, publica: vec![], n: 0 };
    v.visit_program(p);
    let modulo = sin_ext(ruta).to_string();
    let mut o = resolver(&Guion { modulo, archivo: ruta.into(), ambitos: v.v, reglas: Reglas { constructor: "constructor", miembros_a_la_vista: false, yo_supuesto: false, por_texto: false }, entrega: None, publica: v.publica });
    if ruta.contains('/') { let m = sin_ext(ruta); o.renombrar_modulo(m, m, "/") }
    o
}
