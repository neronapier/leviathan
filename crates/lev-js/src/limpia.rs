//! Deshace lo que hace un minificador. Cada regla conserva el significado: el orden en que se evalúa todo,
//! los valores y el nombre de las funciones anónimas.
use oxc::allocator::{Allocator, ArenaVec, TakeIn};
use oxc::ast::ast::*;
use oxc::ast::builder::AstBuilder;
use oxc::ast_visit::{walk_mut, Visit, VisitMut};
use oxc::semantic::Scoping;
use oxc::span::{GetSpan, SPAN};

struct Limpia<'a> {
    b: AstBuilder<'a>,
    a: &'a Allocator,
    /// `undefined` e `Infinity` son los globales en todo el programa.
    globales: bool,
}

pub fn limpiar<'a>(a: &'a Allocator, p: &mut Program<'a>, s: &Scoping) {
    struct Con(bool);
    impl<'a> Visit<'a> for Con {
        fn visit_with_statement(&mut self, _: &WithStatement<'a>) { self.0 = true; }
        fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
            self.0 |= matches!(&c.callee, Expression::Identifier(f) if f.name == "eval");
            oxc::ast_visit::walk::walk_call_expression(self, c);
        }
    }
    let mut c = Con(false);
    c.visit_program(p);
    let globales = !c.0 && !s.symbol_names().any(|n| n == "undefined" || n == "Infinity");
    Limpia { b: AstBuilder::from_program(a, p), a, globales }.visit_program(p);
}

/// Una función o clase sin nombre toma el de la variable a la que se asigna directamente.
fn anonima(e: &Expression) -> bool {
    match e {
        Expression::FunctionExpression(f) => f.id.is_none(),
        Expression::ClassExpression(c) => c.id.is_none(),
        Expression::ArrowFunctionExpression(_) => true,
        _ => false,
    }
}
fn literal(e: &Expression) -> bool {
    match e {
        Expression::StringLiteral(_) | Expression::NumericLiteral(_) | Expression::BooleanLiteral(_) | Expression::NullLiteral(_) | Expression::BigIntLiteral(_) => true,
        Expression::UnaryExpression(u) => matches!(u.operator, UnaryOperator::Void | UnaryOperator::UnaryNegation) && matches!(u.argument, Expression::NumericLiteral(_)),
        _ => false,
    }
}
fn numero(e: &Expression) -> Option<f64> {
    match e { Expression::NumericLiteral(n) => Some(n.value), _ => None }
}

impl<'a> Limpia<'a> {
    fn quita(&self, e: &mut Expression<'a>) -> Expression<'a> {
        e.take_in(&self.a)
    }
    fn bloque(&self, v: impl IntoIterator<Item = Statement<'a>>) -> Statement<'a> {
        Statement::new_block_statement(SPAN, ArenaVec::from_iter_in(v, &self.b), &self.b)
    }
    fn sola(&self, e: Expression<'a>) -> Statement<'a> {
        Statement::new_expression_statement(e.span(), e, &self.b)
    }
    fn si(&self, c: Expression<'a>, a: Statement<'a>, b: Option<Statement<'a>>) -> Statement<'a> {
        Statement::new_if_statement(SPAN, c, a, b, &self.b)
    }
    /// La condición contraria; solo vale donde se usa como condición.
    fn no(&self, mut e: Expression<'a>) -> Expression<'a> {
        match &mut e {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => return self.quita(&mut u.argument),
            Expression::BinaryExpression(b) => {
                // Con `<` no: si uno es NaN, ni `a < b` ni `a >= b` son ciertas.
                let o = match b.operator {
                    BinaryOperator::Equality => BinaryOperator::Inequality,
                    BinaryOperator::Inequality => BinaryOperator::Equality,
                    BinaryOperator::StrictEquality => BinaryOperator::StrictInequality,
                    BinaryOperator::StrictInequality => BinaryOperator::StrictEquality,
                    _ => return Expression::new_unary_expression(SPAN, UnaryOperator::LogicalNot, e, &self.b),
                };
                b.operator = o;
                return e;
            }
            _ => {}
        }
        Expression::new_unary_expression(SPAN, UnaryOperator::LogicalNot, e, &self.b)
    }
    /// `(a, b, c)` → emite `a; b;` y deja `c`.
    fn saca(&self, e: &mut Expression<'a>, v: &mut Vec<Statement<'a>>, nombra: bool) {
        if let Expression::SequenceExpression(s) = e {
            if s.expressions.is_empty() || nombra && s.expressions.last().is_some_and(anonima) || matches!(s.expressions[0], Expression::StringLiteral(_)) {
                return;
            }
            let mut xs = s.expressions.take_in(&self.a);
            let u = xs.pop().unwrap();
            for x in xs {
                self.abre(self.sola(x), v);
            }
            *e = u;
        }
    }
    /// Escribe una sentencia como las que un programador habría escrito.
    fn abre(&self, mut s: Statement<'a>, v: &mut Vec<Statement<'a>>) {
        match &mut s {
            Statement::ExpressionStatement(x) => {
                self.saca(&mut x.expression, v, false);
                match &mut x.expression {
                    Expression::LogicalExpression(l) if l.operator != LogicalOperator::Coalesce => {
                        let (a, b) = (self.quita(&mut l.left), self.quita(&mut l.right));
                        let c = if l.operator == LogicalOperator::And { a } else { self.no(a) };
                        return v.push(self.si(c, self.bloque([self.sola(b)]), None));
                    }
                    Expression::ConditionalExpression(c) => {
                        let (t, a, b) = (self.quita(&mut c.test), self.quita(&mut c.consequent), self.quita(&mut c.alternate));
                        return v.push(self.si(t, self.bloque([self.sola(a)]), Some(self.bloque([self.sola(b)]))));
                    }
                    // El valor no se usa: `!function () {…}()`, `void f()`.
                    Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::LogicalNot | UnaryOperator::Void) && !literal(&u.argument) => {
                        let e = self.quita(&mut u.argument);
                        return self.abre(self.sola(e), v);
                    }
                    _ => {}
                }
            }
            Statement::ReturnStatement(r) => if let Some(e) = &mut r.argument {
                self.saca(e, v, false);
                match e {
                    Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void && !literal(&u.argument) => {
                        let x = self.quita(&mut u.argument);
                        self.abre(self.sola(x), v);
                        r.argument = None;
                    }
                    Expression::ConditionalExpression(c) if [&c.consequent, &c.alternate].iter().any(|x| matches!(x, Expression::SequenceExpression(_) | Expression::ConditionalExpression(_))) => {
                        let (t, a, b) = (self.quita(&mut c.test), self.quita(&mut c.consequent), self.quita(&mut c.alternate));
                        let vuelve = |e| Statement::new_return_statement(SPAN, Some(e), &self.b);
                        v.push(self.si(t, self.bloque([vuelve(a)]), None));
                        return self.abre(vuelve(b), v);
                    }
                    _ => {}
                }
            },
            Statement::ThrowStatement(t) => self.saca(&mut t.argument, v, false),
            Statement::IfStatement(i) => self.saca(&mut i.test, v, false),
            Statement::SwitchStatement(i) => self.saca(&mut i.discriminant, v, false),
            Statement::ForStatement(f) => {
                if let Some(ForStatementInit::SequenceExpression(q)) = &mut f.init {
                    if !matches!(q.expressions[0], Expression::StringLiteral(_)) {
                        let mut xs = q.expressions.take_in(&self.a);
                        let u = xs.pop().unwrap();
                        xs.into_iter().for_each(|x| self.abre(self.sola(x), v));
                        f.init = Some(u.into());
                    }
                }
                if f.init.is_none() && f.update.is_none() {
                    let t = f.test.take().unwrap_or_else(|| Expression::new_boolean_literal(SPAN, true, &self.b));
                    s = Statement::new_while_statement(SPAN, t, f.body.take_in(&self.a), &self.b);
                }
            }
            Statement::VariableDeclaration(d) if !d.declare => {
                for mut x in d.declarations.take_in(&self.a) {
                    if let Some(e) = &mut x.init {
                        self.saca(e, v, true);
                    }
                    v.push(Statement::VariableDeclaration(VariableDeclaration::boxed(SPAN, d.kind, ArenaVec::from_array_in([x], &self.b), false, &self.b)));
                }
                return;
            }
            Statement::EmptyStatement(_) => return,
            _ => {}
        }
        v.push(s);
    }
    fn cuerpo(&self, s: &mut Statement<'a>) {
        if !matches!(s, Statement::BlockStatement(_)) {
            let x = s.take_in(&self.a);
            *s = self.bloque([x]);
        }
    }
}

impl<'a> VisitMut<'a> for Limpia<'a> {
    fn visit_statements(&mut self, l: &mut ArenaVec<'a, Statement<'a>>) {
        let mut v = Vec::with_capacity(l.len());
        for s in l.take_in(&self.a) {
            self.abre(s, &mut v);
        }
        *l = ArenaVec::from_iter_in(v, &self.b);
        walk_mut::walk_statements(self, l);
    }
    fn visit_if_statement(&mut self, i: &mut IfStatement<'a>) {
        self.cuerpo(&mut i.consequent);
        if let Some(e) = &mut i.alternate {
            if !matches!(e, Statement::IfStatement(x) if !matches!(x.test, Expression::SequenceExpression(_))) {
                self.cuerpo(e);
                if matches!(&i.test, Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot) {
                    let t = self.quita(&mut i.test);
                    i.test = self.no(t);
                    std::mem::swap(&mut i.consequent, e);
                }
            }
        }
        walk_mut::walk_if_statement(self, i);
    }
    fn visit_for_statement(&mut self, f: &mut ForStatement<'a>) { self.cuerpo(&mut f.body); walk_mut::walk_for_statement(self, f); }
    fn visit_for_in_statement(&mut self, f: &mut ForInStatement<'a>) { self.cuerpo(&mut f.body); walk_mut::walk_for_in_statement(self, f); }
    fn visit_for_of_statement(&mut self, f: &mut ForOfStatement<'a>) { self.cuerpo(&mut f.body); walk_mut::walk_for_of_statement(self, f); }
    fn visit_while_statement(&mut self, f: &mut WhileStatement<'a>) { self.cuerpo(&mut f.body); walk_mut::walk_while_statement(self, f); }
    fn visit_do_while_statement(&mut self, f: &mut DoWhileStatement<'a>) { self.cuerpo(&mut f.body); walk_mut::walk_do_while_statement(self, f); }
    fn visit_expression(&mut self, e: &mut Expression<'a>) {
        walk_mut::walk_expression(self, e);
        let nuevo = match e {
            Expression::UnaryExpression(u) => match (u.operator, numero(&u.argument)) {
                (UnaryOperator::LogicalNot, Some(n)) if n == 0.0 || n == 1.0 => Expression::new_boolean_literal(u.span, n == 0.0, &self.b),
                (UnaryOperator::Void, Some(_)) if self.globales => Expression::new_identifier(u.span, "undefined", &self.b),
                _ => return,
            },
            Expression::BinaryExpression(b) => {
                if b.operator == BinaryOperator::Division && self.globales && numero(&b.left) == Some(1.0) && numero(&b.right) == Some(0.0) {
                    Expression::new_identifier(b.span, "Infinity", &self.b)
                } else if literal(&b.left) && !literal(&b.right) {
                    // Una constante no tiene efectos: da igual cuál se evalúa antes.
                    b.operator = match b.operator {
                        BinaryOperator::Equality | BinaryOperator::Inequality | BinaryOperator::StrictEquality | BinaryOperator::StrictInequality => b.operator,
                        BinaryOperator::LessThan => BinaryOperator::GreaterThan,
                        BinaryOperator::GreaterThan => BinaryOperator::LessThan,
                        BinaryOperator::LessEqualThan => BinaryOperator::GreaterEqualThan,
                        BinaryOperator::GreaterEqualThan => BinaryOperator::LessEqualThan,
                        _ => return,
                    };
                    let b = &mut **b;
                    return std::mem::swap(&mut b.left, &mut b.right);
                } else {
                    return;
                }
            }
            _ => return,
        };
        *e = nuevo;
    }
}
