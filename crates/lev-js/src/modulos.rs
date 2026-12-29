//! Módulos dentro de un paquete de webpack, browserify o esbuild.
use oxc::allocator::{Allocator, ArenaVec, TakeIn};
use oxc::ast::ast::*;
use oxc::ast_visit::{walk, Visit};
use oxc::span::GetSpan;
use rustc_hash::FxHashSet;

pub struct Modulo {
    pub id: String,
    pub ruta: String,
    pub origen: &'static str,
    /// La función del módulo, como expresión.
    pub texto: String,
    pub parametros: &'static [&'static str],
    /// Cómo llama a los módulos que pide, y el número de cada uno.
    pub pide: Vec<(String, String)>,
}

struct Busca<'t> {
    t: &'t str,
    v: Vec<Modulo>,
    rutas: FxHashSet<String>,
}

pub fn buscar(p: &Program, t: &str) -> Vec<Modulo> {
    let mut b = Busca { t, v: vec![], rutas: FxHashSet::default() };
    b.visit_program(p);
    b.v
}

pub fn clave(k: &PropertyKey) -> Option<String> {
    match k {
        PropertyKey::StaticIdentifier(x) => Some(x.name.to_string()),
        PropertyKey::StaticStringLiteral(x) => x.value.as_str().map(String::from),
        PropertyKey::StaticNumericLiteral(x) => Some(x.value.to_string()),
        _ => None,
    }
}
/// ¿Usa sus parámetros como un módulo de webpack: `module.exports`, `exports.x = …`, `require(12)`?
fn huella(v: Valor) -> bool {
    struct H<'n> { p: [Option<&'n str>; 3], si: bool }
    impl H<'_> {
        fn es(&self, e: &Expression, i: usize) -> bool {
            matches!(e, Expression::Identifier(x) if Some(x.name.as_str()) == self.p[i])
        }
    }
    impl<'a> Visit<'a> for H<'_> {
        fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
            self.si |= m.property.name == "exports" && self.es(&m.object, 0);
            walk::walk_static_member_expression(self, m);
        }
        fn visit_assignment_expression(&mut self, a: &AssignmentExpression<'a>) {
            self.si |= matches!(&a.left, AssignmentTarget::StaticMemberExpression(m) if self.es(&m.object, 1));
            walk::walk_assignment_expression(self, a);
        }
        fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
            self.si |= match (&c.callee, &c.arguments[..]) {
                (f, [Argument::NumericLiteral(_)]) => self.es(f, 2),
                (f, [Argument::StringLiteral(s)]) => self.es(f, 2) && s.value.as_str().is_some_and(|s| s.contains('/')),
                // `require.d(exports, …)`, `require.r(exports)`.
                (Expression::StaticMemberExpression(m), [a, ..]) => self.es(&m.object, 2) && a.as_expression().is_some_and(|a| self.es(a, 1)),
                _ => false,
            };
            walk::walk_call_expression(self, c);
        }
    }
    let ps = match v {
        Valor::Exp(Expression::FunctionExpression(f)) => &f.params,
        Valor::Metodo(f) => &f.params,
        Valor::Exp(Expression::ArrowFunctionExpression(f)) => &f.params,
        _ => return false,
    };
    let n = |i: usize| match &ps.items.get(i)?.pattern { BindingPattern::BindingIdentifier(b) => Some(b.name.as_str()), _ => None };
    let mut h = H { p: [n(0), n(1), n(2)], si: false };
    match v { Valor::Exp(e) => h.visit_expression(e), Valor::Metodo(f) => if let Some(b) = &f.body { h.visit_function_body(b) } }
    h.si
}

/// Clave, función y si está escrita como método.
type Entrada<'e, 'a> = (String, Valor<'e, 'a>);
#[derive(Clone, Copy)]
enum Valor<'e, 'a> {
    Exp(&'e Expression<'a>),
    Metodo(&'e Function<'a>),
}
fn entrada<'e, 'a>(p: &'e ObjectPropertyKind<'a>) -> Option<Entrada<'e, 'a>> {
    match p {
        ObjectPropertyKind::ObjectProperty(p) => Some((clave(&p.key)?, Valor::Exp(&p.value))),
        ObjectPropertyKind::MethodProperty(p) if p.kind == ObjectMethodKind::Method => Some((clave(&p.key)?, Valor::Metodo(&p.value))),
        _ => None,
    }
}
impl Valor<'_, '_> {
    fn funcion(self) -> Option<usize> {
        match self { Valor::Exp(e) => funcion(e), Valor::Metodo(f) => corriente(&f.params, f.r#async || f.generator) }
    }
}
fn corriente(p: &FormalParameters, raro: bool) -> Option<usize> {
    (!raro && p.rest.is_none() && p.items.iter().all(|x| matches!(x.pattern, BindingPattern::BindingIdentifier(_)) && x.initializer.is_none())).then_some(p.items.len())
}
/// Número de parámetros si es una función corriente, que se puede leer suelta.
fn funcion(e: &Expression) -> Option<usize> {
    match e {
        Expression::FunctionExpression(f) => corriente(&f.params, f.r#async || f.generator),
        Expression::ArrowFunctionExpression(f) => corriente(&f.params, f.r#async),
        _ => None,
    }
}

impl Busca<'_> {
    fn suma(&mut self, id: String, nombre: &str, e: Valor, origen: &'static str, parametros: &'static [&'static str]) {
        let (s, metodo) = match e { Valor::Exp(e) => (e.span(), false), Valor::Metodo(f) => (f.span, true) };
        let f = &self.t[s.start as usize..s.end as usize];
        let base = crate::mapa::ruta(nombre);
        let base = if [".js", ".mjs", ".cjs", ".jsx", ".ts", ".tsx"].iter().any(|x| base.ends_with(x)) { base } else { format!("{base}.js") };
        let mut ruta = base.clone();
        let mut k = 1;
        while !self.rutas.insert(ruta.to_lowercase()) {
            k += 1;
            ruta = format!("{k}/{base}");
        }
        self.v.push(Modulo { id, ruta, origen, texto: format!("({}{f})", if metodo { "function" } else { "" }), parametros, pide: vec![] });
    }
    /// webpack: `{123: (module, exports, require) => {…}}`; browserify: `{1: [function (require, module, exports) {…}, {"./a": 2}]}`.
    fn tabla(&mut self, o: &ObjectExpression) -> bool {
        let mut v = vec![];
        let mut nombres = rustc_hash::FxHashMap::default();
        for p in &o.properties {
            let Some((k, p)) = entrada(p) else { return false };
            if let Valor::Exp(Expression::ArrayExpression(a)) = p {
                let [ArrayExpressionElement::FunctionExpression(_), ArrayExpressionElement::ObjectExpression(d)] = &a.elements[..] else { return false };
                for x in &d.properties {
                    let ObjectPropertyKind::ObjectProperty(x) = x else { return false };
                    if let (Some(n), Expression::NumericLiteral(i)) = (clave(&x.key), &x.value) {
                        nombres.entry(i.value.to_string()).or_insert(n);
                    }
                }
            } else if p.funcion().is_none_or(|n| n > 3) {
                return false;
            }
            v.push((k, p));
        }
        // Un objeto de funciones cualquiera no es un paquete: las claves han de ser números o rutas.
        if v.is_empty() || !v.iter().all(|(k, _)| k.bytes().all(|c| c.is_ascii_digit()) || k.contains('/')) {
            return false;
        }
        // Las claves numéricas tampoco bastan: alguna función ha de comportarse como un módulo.
        if !v.iter().any(|(_, p)| matches!(p, Valor::Exp(Expression::ArrayExpression(_))) || huella(*p)) {
            return false;
        }
        for (k, p) in v {
            match p {
                Valor::Exp(Expression::ArrayExpression(a)) => if let Some(e) = a.elements[0].as_expression() {
                    if funcion(e).is_some() {
                        let n = nombres.get(&k).map_or_else(|| k.clone(), |n| format!("{}_{k}", n.trim_end_matches(".js")));
                        self.suma(k, &n, Valor::Exp(e), "browserify", &["require", "module", "exports"]);
                        if let (ArrayExpressionElement::ObjectExpression(d), Some(m)) = (&a.elements[1], self.v.last_mut()) {
                            m.pide = d.properties.iter().filter_map(|x| match x { ObjectPropertyKind::ObjectProperty(x) => match &x.value { Expression::NumericLiteral(i) => Some((clave(&x.key)?, i.value.to_string())), _ => None }, _ => None }).collect();
                        }
                    }
                },
                e => self.suma(k.clone(), &k, e, "webpack", &["module", "exports", "__webpack_require__"]),
            }
        }
        true
    }
}

impl<'a> Visit<'a> for Busca<'_> {
    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        // esbuild: `__commonJS({"src/a.js"(exports, module) {…}})`
        if let ([Argument::ObjectExpression(o)], Expression::Identifier(_)) = (&c.arguments[..], &c.callee) {
            if let Some((k, p)) = if let [p] = &o.properties[..] { entrada(p) } else { None } {
                if let Some(0..=2) = p.funcion() {
                    if k.contains('/') || k.ends_with("js") && k.contains('.') {
                        self.suma(k.clone(), &k, p, "esbuild", &["exports", "module"]);
                        return;
                    }
                }
            }
        }
        walk::walk_call_expression(self, c);
    }
    fn visit_object_expression(&mut self, o: &ObjectExpression<'a>) {
        if !self.tabla(o) {
            walk::walk_object_expression(self, o);
        }
    }
    fn visit_array_expression(&mut self, a: &ArrayExpression<'a>) {
        // webpack 4 y anteriores: los módulos son los elementos de una lista y su número es la posición.
        let fs = a.elements.iter().filter(|e| !matches!(e, ArrayExpressionElement::Elision(_))).count();
        let modulos = || a.elements.iter().filter_map(|e| e.as_expression()).filter(|e| huella(Valor::Exp(e))).count();
        let ok = fs > 1 && a.elements.iter().all(|e| match e {
            ArrayExpressionElement::Elision(_) => true,
            e => e.as_expression().and_then(funcion).is_some_and(|n| n <= 3),
        }) && a.elements.iter().any(|e| e.as_expression().and_then(funcion).is_some_and(|n| n >= 2)) && modulos() * 2 >= fs;
        if !ok {
            return walk::walk_array_expression(self, a);
        }
        for (i, e) in a.elements.iter().enumerate() {
            if let Some(e) = e.as_expression() {
                self.suma(i.to_string(), &i.to_string(), Valor::Exp(e), "webpack", &["module", "exports", "__webpack_require__"]);
            }
        }
    }
}

/// `(function (…) { cuerpo })` → `cuerpo`.
pub fn desenvolver<'a>(a: &'a Allocator, p: &mut Program<'a>) {
    let [Statement::ExpressionStatement(s)] = &mut p.body[..] else { return };
    if let Expression::ArrowFunctionExpression(f) = &mut s.expression {
        // `e => expresión`: lo que devuelve un módulo no se usa.
        if let Some(e) = f.body.as_expression_mut() {
            let e = e.take_in(&a);
            s.expression = e;
            return;
        }
    }
    let (d, v): (ArenaVec<Directive>, ArenaVec<Statement>) = match &mut s.expression {
        Expression::FunctionExpression(f) => match &mut f.body { Some(b) => (b.directives.take_in(&a), b.statements.take_in(&a)), None => return },
        Expression::ArrowFunctionExpression(f) => match &mut f.body { ArrowFunctionBody::FunctionBody(b) => (b.directives.take_in(&a), b.statements.take_in(&a)), _ => return },
        _ => return,
    };
    p.directives = d;
    p.body = v;
}
