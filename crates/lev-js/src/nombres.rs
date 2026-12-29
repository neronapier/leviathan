//! Nombres para las variables que el minificador dejó en una o dos letras, tomados del propio código.
//! Un nombre nunca se inventa y nunca captura ni tapa a otro.
use oxc::ast::ast::*;
use oxc::ast_visit::{walk, Visit};
use oxc::semantic::{ScopeFlags, ScopeId, Scoping, SymbolId};
use rustc_hash::{FxHashMap, FxHashSet};

struct Pistas<'s> {
    s: &'s Scoping,
    v: Vec<(SymbolId, String)>,
    vistos: FxHashSet<SymbolId>,
    fijos: FxHashSet<SymbolId>,
    intocable: bool,
}

pub fn renombrar(p: &Program, s: &mut Scoping, parametros: &[&str]) {
    let mut v = Pistas { s, v: vec![], vistos: FxHashSet::default(), fijos: FxHashSet::default(), intocable: false };
    // Los parámetros del módulo tienen un papel conocido.
    if let [Statement::ExpressionStatement(e)] = &p.body[..] {
        let ps = match &e.expression { Expression::FunctionExpression(f) => Some(&f.params), Expression::ArrowFunctionExpression(f) => Some(&f.params), _ => None };
        for (x, n) in ps.iter().flat_map(|x| &x.items).zip(parametros) {
            if let BindingPattern::BindingIdentifier(b) = &x.pattern {
                v.pista(b, n, true);
            }
        }
    }
    v.visit_program(p);
    if v.intocable {
        return;
    }
    let (pistas, fijos) = (v.v, v.fijos);
    // Todo lo que ya se llama de cada manera: dónde se declara y dónde se usa.
    let mut hay: FxHashMap<String, Vec<(Option<ScopeId>, Vec<ScopeId>)>> = FxHashMap::default();
    let usos = |s: &Scoping, x: SymbolId| -> Vec<ScopeId> { s.get_resolved_references(x).map(|r| r.scope_id()).collect() };
    for x in s.symbol_ids() {
        hay.entry(s.symbol_name(x).into()).or_default().push((Some(s.symbol_scope_id(x)), usos(s, x)));
    }
    for (n, rs) in s.root_unresolved_references() {
        hay.entry(n.to_string()).or_default().push((None, rs.iter().map(|r| s.get_reference(*r).scope_id()).collect()));
    }
    for (x, n) in pistas {
        if fijos.contains(&x) {
            continue;
        }
        let (d, mios) = (s.symbol_scope_id(x), usos(s, x));
        let choca = |n: &str| hay.get(n).is_some_and(|v| v.iter().any(|(o, sus)| {
            *o == Some(d)
                // Otro, más adentro, taparía a este en alguno de sus usos.
                || o.is_some_and(|o| s.scope_is_descendant_of(o, d) && mios.iter().any(|m| *m == o || s.scope_is_descendant_of(*m, o)))
                // Este taparía a otro de más afuera.
                || sus.iter().any(|u| (*u == d || s.scope_is_descendant_of(*u, d)) && o.is_none_or(|o| o != d && s.scope_is_descendant_of(d, o)))
        }));
        let Some(n) = std::iter::once(n.clone()).chain((2..50).map(|k| format!("{n}_{k}"))).find(|n| !choca(n)) else { continue };
        s.set_symbol_name(x, n.as_str().into());
        hay.entry(n).or_default().push((Some(d), mios));
    }
}

fn vale(n: &str) -> bool {
    const NO: &[&str] = &[
        "arguments", "as", "async", "await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else",
        "enum", "eval", "export", "extends", "false", "finally", "for", "function", "get", "if", "implements", "import", "in", "instanceof",
        "interface", "let", "new", "null", "of", "package", "private", "protected", "public", "return", "set", "static", "super", "switch",
        "this", "throw", "true", "try", "typeof", "undefined", "using", "var", "void", "while", "with", "yield", "NaN", "Infinity",
    ];
    n.len() > 2 && n.len() <= 40 && !n.starts_with(|c: char| c.is_ascii_digit()) && n.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'$') && !NO.contains(&n)
}
fn propiedad(e: &Expression) -> Option<String> {
    match e {
        Expression::StaticMemberExpression(m) => Some(m.property.name.to_string()),
        // require("./src/util.js") → util
        Expression::CallExpression(c) => match (&c.callee, &c.arguments[..]) {
            (Expression::Identifier(f), [Argument::StringLiteral(m)]) if f.name == "require" => {
                let n = m.value.as_str()?.rsplit(['/', ':']).next()?.trim_end_matches(".js").trim_end_matches(".json").to_string();
                Some(n.split(['-', '.']).enumerate().map(|(i, p)| match p.chars().next() {
                    Some(c) if i > 0 => c.to_ascii_uppercase().to_string() + &p[c.len_utf8()..],
                    _ => p.into(),
                }).collect())
            }
            _ => None,
        },
        _ => None,
    }
}

impl Pistas<'_> {
    fn pista(&mut self, b: &BindingIdentifier, n: &str, seguro: bool) {
        let Some(x) = b.symbol_id.get() else { return };
        // En un guion corriente, lo declarado fuera de toda función es visible para los demás guiones.
        let global = self.s.symbol_scope_id(x) == self.s.root_scope_id() && !self.s.root_scope_flags().is_strict_mode();
        if (seguro || b.name.len() <= 2 && vale(n)) && !global && self.vistos.insert(x) {
            self.v.push((x, n.into()));
        }
    }
    fn fija(&mut self, p: &BindingPattern) {
        match p {
            BindingPattern::BindingIdentifier(b) => { b.symbol_id.get().map(|x| self.fijos.insert(x)); }
            BindingPattern::ObjectPattern(o) => {
                o.properties.iter().for_each(|x| self.fija(&x.value));
                if let Some(r) = &o.rest { self.fija(&r.argument) }
            }
            BindingPattern::ArrayPattern(a) => {
                a.elements.iter().filter_map(|x| x.as_binding_pattern()).for_each(|x| self.fija(x));
                if let Some(r) = &a.rest { self.fija(&r.argument) }
            }
            BindingPattern::AssignmentPattern(a) => self.fija(&a.left),
        }
    }
}

impl<'a> Visit<'a> for Pistas<'_> {
    fn visit_with_statement(&mut self, _: &WithStatement<'a>) {
        self.intocable = true;
    }
    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        // Un `eval` directo ve los nombres de alrededor.
        self.intocable |= matches!(&c.callee, Expression::Identifier(f) if f.name == "eval");
        walk::walk_call_expression(self, c);
    }
    fn visit_export_declaration(&mut self, e: &ExportDeclaration<'a>) {
        if let Declaration::VariableDeclaration(v) = &e.declaration {
            v.declarations.iter().for_each(|d| self.fija(&d.id));
        }
        walk::walk_export_declaration(self, e);
    }
    fn visit_binding_property(&mut self, p: &BindingProperty<'a>) {
        let b = match &p.value { BindingPattern::AssignmentPattern(a) => &a.left, x => x };
        if let (PropertyKey::StaticIdentifier(k), BindingPattern::BindingIdentifier(b)) = (&p.key, b) {
            self.pista(b, &k.name, false);
        }
        walk::walk_binding_property(self, p);
    }
    fn visit_variable_declarator(&mut self, d: &VariableDeclarator<'a>) {
        if let (BindingPattern::BindingIdentifier(b), Some(n)) = (&d.id, d.init.as_ref().and_then(propiedad)) {
            self.pista(b, &n, false);
        }
        walk::walk_variable_declarator(self, d);
    }
    fn visit_function(&mut self, f: &Function<'a>, fl: ScopeFlags) {
        if let Some(b) = &f.body {
            self.campos(&f.params, b);
        }
        walk::walk_function(self, f, fl);
    }
}
impl Pistas<'_> {
    /// `this.nombre = e` con `e` parámetro.
    fn campos(&mut self, ps: &FormalParameters, b: &FunctionBody) {
        for s in &b.statements {
            let Statement::ExpressionStatement(s) = s else { continue };
            let Expression::AssignmentExpression(a) = &s.expression else { continue };
            let (AssignmentTarget::StaticMemberExpression(m), Expression::Identifier(v)) = (&a.left, &a.right) else { continue };
            if !matches!(m.object, Expression::ThisExpression(_)) || a.operator != AssignmentOperator::Assign {
                continue;
            }
            for p in &ps.items {
                if let BindingPattern::BindingIdentifier(b) = &p.pattern {
                    if b.name == v.name {
                        self.pista(b, m.property.name.trim_start_matches('_'), false);
                    }
                }
            }
        }
    }
}
