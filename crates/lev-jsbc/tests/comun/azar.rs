//! Programas JavaScript al azar, siempre los mismos para la misma semilla.
//! Terminan siempre (bucles con contador) y evitan lo que Hermes hace distinto que la norma (`let` por vuelta).
use std::fmt::Write;

struct Azar(u64);
impl Azar {
    fn n(&mut self, m: u32) -> u32 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % m as u64) as u32
    }
    fn si(&mut self, de: u32) -> bool { self.n(de) == 0 }
}

struct G { a: Azar, s: String, sangria: usize, vars: Vec<String>, fijas: Vec<String>, funs: Vec<(String, usize)>, gens: Vec<(String, usize)>, clases: Vec<String>, usa_clases: bool, asinc: bool, n: u32, bucles: Vec<(String, bool)>, en_gen: bool, en_asinc: bool, en_fun: bool, prof: u32, en_final: bool, this: bool }

impl G {
    fn nombre(&mut self, p: &str) -> String { self.n += 1; format!("{p}{}", self.n) }
    fn l(&mut self, t: &str) { for _ in 0..self.sangria { self.s.push_str("  ") } self.s.push_str(t); self.s.push('\n'); }
    fn var(&mut self) -> String { let i = self.a.n(self.vars.len() as u32) as usize; self.vars[i].clone() }
    fn lee(&mut self) -> String { let k = self.vars.len() + self.fijas.len(); let i = self.a.n(k as u32) as usize; if i < self.vars.len() { self.vars[i].clone() } else { self.fijas[i - self.vars.len()].clone() } }
    fn hoja(&mut self) -> String {
        match self.a.n(14) {
            0..=5 => self.lee(),
            6..=8 => self.a.n(12).to_string(),
            9 => format!("\"{}\"", ["a", "bc", "", "7", "x y"][self.a.n(5) as usize]),
            10 => ["true", "false", "null", "undefined"][self.a.n(4) as usize].into(),
            11 => ["1.5", "-1", "1e3", "255", "NaN", "-0"][self.a.n(6) as usize].into(),
            12 => "g0".into(),
            _ => if self.this { "this.z".into() } else { self.lee() },
        }
    }
    fn args(&mut self, k: usize, d: u32) -> String {
        let k = if self.a.si(6) { self.a.n(5) as usize } else { k };
        let mut v: Vec<String> = (0..k).map(|_| self.ex(d)).collect();
        if self.a.si(12) { let e = self.ex(0); v.push(format!("...l({e})")) }
        v.join(", ")
    }
    fn ex(&mut self, d: u32) -> String {
        if d == 0 { return self.hoja() }
        let d = d - 1;
        match self.a.n(34) {
            0..=6 => { let o = ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", ">>>", "+", "-", "**"][self.a.n(14) as usize]; let (a, b) = (self.ex(d), self.ex(d)); format!("({a} {o} {b})").replace("(-1 **", "((-1) **").replace("(-0 **", "((-0) **") }
            7..=10 => { let o = ["<", ">", "<=", ">=", "==", "!=", "===", "!=="][self.a.n(8) as usize]; let (a, b) = (self.ex(d), self.ex(d)); format!("({a} {o} {b})") }
            11..=13 => { let o = ["&&", "||"][self.a.n(2) as usize]; let (a, b) = (self.ex(d), self.ex(d)); format!("({a} {o} {b})") }
            // Como condición, todos los compiladores de Hermes traducen mal `(x || 3) ?? y`: lo dejan en `x != null`.
            14 => { let (a, b) = (self.ex(d), self.ex(d)); if a.contains("||") || a.contains("&&") { format!("(n({a}) ?? {b})") } else { format!("({a} ?? {b})") } }
            15 | 16 => { let (a, b, c) = (self.ex(d), self.ex(d), self.ex(d)); format!("({a} ? {b} : {c})") }
            17 => { let a = self.ex(d); let o = ["!", "-", "~", "+", "typeof ", "!!"][self.a.n(6) as usize]; if o == "-" || o == "+" { format!("({o}n({a}))") } else { format!("({o}{a})") } }
            18 | 19 => { let v = self.var(); ["++", "--"][self.a.n(2) as usize].to_string() + &v }
            20 => { let v = self.var(); format!("n({v}{})", ["++", "--"][self.a.n(2) as usize]) }
            21 => { let v = self.var(); let e = self.ex(d); let o = ["=", "+=", "-=", "*=", "|=", "&&=", "||=", "??="][self.a.n(8) as usize]; format!("({v} {o} {e})") }
            22 | 23 => { let e = self.ex(d); let k = self.a.n(100); format!("t({k}, {e})") }
            24 | 25 if !self.funs.is_empty() => { let i = self.a.n(self.funs.len() as u32) as usize; let (f, k) = self.funs[i].clone(); let a = self.args(k, d); format!("{f}({a})") }
            26 => { let k = self.a.n(4); let v: Vec<String> = (0..k).map(|_| self.ex(d)).collect(); let i = self.ex(d); format!("l([{}])[n({i}) & 3]", v.join(", ")) }
            27 => { let (a, b) = (self.ex(d), self.ex(d)); let k = ["a", "b", "c"][self.a.n(3) as usize]; format!("({{ a: {a}, b: {b} }}).{k}") }
            28 => { let (a, b) = (self.ex(d), self.ex(d)); format!("(`<${{{a}}}|${{{b}}}>`)") }
            29 => { let e = self.lee(); format!("o({e})?.x?.y") }
            30 => { let (a, b) = (self.ex(d), self.ex(d)); format!("({a}, {b})") }
            31 if self.en_gen => { let e = self.ex(d); format!("(yield {e})") }
            31 if self.en_asinc => { let e = self.ex(d); format!("(await {e})") }
            32 if !self.gens.is_empty() => { let i = self.a.n(self.gens.len() as u32) as usize; let (f, k) = self.gens[i].clone(); let a = self.args(k, d); if self.en_gen && self.a.si(2) { format!("(yield* {f}({a}))") } else { format!("toma({f}({a}), {})", self.a.n(4)) } }
            33 if !self.clases.is_empty() => { let i = self.a.n(self.clases.len() as u32) as usize; let c = self.clases[i].clone(); let a = self.args(2, d); let m = ["m()", "g", "p", "q", "m(3)"][self.a.n(5) as usize]; format!("new {c}({a}).{m}") }
            _ => self.hoja(),
        }
    }
    fn bloque(&mut self, k: u32) { self.sangria += 1; let (n, f, h, g) = (self.vars.len(), self.fijas.len(), self.funs.len(), self.gens.len()); for _ in 0..k { self.st() } self.vars.truncate(n); self.fijas.truncate(f); self.funs.truncate(h); self.gens.truncate(g); self.sangria -= 1; }
    fn st(&mut self) {
        if self.prof > 4 { let e = self.ex(1); let k = self.a.n(100); return self.l(&format!("t({k}, {e});")) }
        self.prof += 1;
        match self.a.n(30) {
            0..=3 => { let v = self.var(); let e = self.ex(3); self.l(&format!("{v} = {e};")) }
            4 | 5 => { let n = self.nombre("v"); let e = self.ex(2); let q = ["let", "var", "let"][self.a.n(3) as usize]; self.l(&format!("{q} {n} = {e};")); if self.prof == 1 { self.vars.push(n) } else { self.fijas.push(n) } }
            6..=8 => { let e = self.ex(2); let k = self.a.n(100); self.l(&format!("t({k}, {e});")) }
            9..=12 => {
                let e = self.ex(2);
                self.l(&format!("if ({e}) {{"));
                let k = 1 + self.a.n(3);
                self.bloque(k);
                while self.a.si(3) { let e = self.ex(2); self.l(&format!("}} else if ({e}) {{")); self.bloque(1) }
                if self.a.si(2) { self.l("} else {"); let k = 1 + self.a.n(2); self.bloque(k) }
                self.l("}");
            }
            13..=16 => {
                let i = self.nombre("i");
                let et = self.nombre("E");
                let m = 1 + self.a.n(4);
                let pre = if self.a.si(2) { format!("{et}: ") } else { String::new() };
                let k = 1 + self.a.n(3);
                let f = self.a.n(5);
                match f {
                    0 | 1 => self.l(&format!("{pre}for (let {i} = 0; {i} < {m}; {i}++) {{")),
                    2 => { let e = self.ex(1); self.l(&format!("var {i} = 0;")); self.l(&format!("{pre}while ({i}++ < {m} && t(1, {e}) !== 3) {{")) }
                    3 => { self.l(&format!("var {i} = {m};")); self.l(&format!("{pre}do {{")) }
                    _ => { let e = self.ex(1); if self.a.si(2) { self.l(&format!("{pre}for (const {i} of l([{e}, 1, {m}])) {{")) } else { self.l(&format!("{pre}for (const {i} in {{ a: {e}, b: 1 }}) {{")) } }
                }
                self.bucles.push((if pre.is_empty() { String::new() } else { et }, true));
                self.fijas.push(i.clone());
                let f0 = std::mem::replace(&mut self.en_final, false);
                self.bloque(k);
                self.en_final = f0;
                self.bucles.pop();
                if f == 3 { let e = self.ex(1); self.l(&format!("}} while (--{i} > 0 && t(2, {e}) !== 4);")) } else { self.l("}") }
                self.fijas.pop();
            }
            17 | 18 if !self.bucles.is_empty() && !self.en_final => {
                let i = self.a.n(self.bucles.len() as u32) as usize;
                let (e, b) = self.bucles[i].clone();
                let q = if b && self.a.si(2) { "continue" } else { "break" };
                let t = if e.is_empty() { if self.bucles.last().is_some_and(|b| b.1) { q.to_string() } else { "break".into() } } else { format!("{q} {e}") };
                let c = self.ex(2);
                self.l(&format!("if ({c}) {t};"));
            }
            19 if self.en_fun && !self.en_final => { let c = self.ex(1); let e = self.ex(2); if self.a.si(3) { self.l(&format!("return {e};")) } else { self.l(&format!("if ({c}) return {e};")) } }
            20..=22 => {
                self.l("try {");
                let k = 1 + self.a.n(3);
                self.bloque(k);
                let m = self.a.n(3);
                if m != 0 { let e = self.nombre("e"); self.l(&format!("}} catch ({e}) {{")); self.fijas.push(format!("m({e})")); self.bloque(1 + k / 2); self.fijas.pop(); }
                if m != 1 { self.l("} finally {"); let f = std::mem::replace(&mut self.en_final, true); let g = std::mem::take(&mut self.bucles); self.bloque(1); self.bucles = g; self.en_final = f }
                self.l("}");
            }
            23 => { let e = self.ex(1); let c = self.ex(1); self.l(&format!("if ({c}) throw {e};")) }
            24 | 25 => {
                let e = self.ex(1);
                // `switch (-0)`: Hermes hasta la versión 94 descarta por error el `case 0`.
                let e = if e == "-0" { "0".into() } else { e };
                self.l(&format!("switch ({e}) {{"));
                self.sangria += 1;
                self.bucles.push((String::new(), false));
                let k = if self.a.si(4) { 12 } else { 4 };
                let k = 1 + self.a.n(k);
                let d = self.a.n(k + 2);
                let tx = self.a.si(3);
                for i in 0..k {
                    if i == d { self.l("default:") } else if tx { let c = ["a", "bc", "", "7", "x y", "q", "r", "s", "u", "v", "w", "z"][i as usize]; self.l(&format!("case \"{c}\":")) } else { self.l(&format!("case {i}:")) }
                    if self.a.si(3) { continue }
                    self.bloque(1);
                    if !self.a.si(3) { self.sangria += 1; self.l("break;"); self.sangria -= 1 }
                }
                self.bucles.pop();
                self.sangria -= 1;
                self.l("}");
            }
            26 => { let f = self.nombre("f"); let q = self.a.n(3); self.fun(&f, q); }
            27 => { let (a, b) = (self.nombre("d"), self.nombre("d")); let (x, y) = (self.ex(1), self.ex(1)); if self.a.si(2) { self.l(&format!("const [{a}, {b} = {y}] = l([{x}, {y}]);")) } else { self.l(&format!("const {{ a: {a}, b: {b} = {y} }} = {{ a: {x} }};")) } self.fijas.push(a); self.fijas.push(b) }
            28 => { let v = self.var(); let e = self.ex(2); let (k, j) = (self.a.n(4), self.a.n(4)); self.l(&format!("h.p{k} = {e}; {v} = h.p{j};")) }
            _ => { let e = self.ex(3); self.l(&format!("{e};")) }
        }
        self.prof -= 1;
    }
    /// Declara una función: normal, flecha o generadora.
    fn fun(&mut self, f: &str, q: u32) {
        let k = self.a.n(4) as usize;
        let mut ps: Vec<String> = (0..k).map(|_| self.nombre("a")).collect();
        let nombres = ps.clone();
        if k > 0 && self.a.si(4) { let e = self.a.n(9); ps[k - 1] = format!("{} = {e}", ps[k - 1]) }
        let (gen_, asi) = (q == 2 && self.a.si(2), q == 2 && self.asinc && self.a.si(2));
        let asi = asi && !gen_;
        // Hermes hasta la 96 saca del `catch` las funciones que se declaran en él, y ahí la variable del `catch` pasa a ser
        // una global que no existe: el fallo ya está en el bytecode. Dentro de un `catch` van como expresión.
        let expresion = q != 1 && self.fijas.iter().any(|x| x.starts_with("m("));
        let (pre, est, ps) = (if asi { "async " } else { "" }, if gen_ { "*" } else { "" }, ps.join(", "));
        self.l(&if q == 1 { format!("const {f} = ({ps}) => {{") } else if expresion { format!("const {f} = {pre}function{est} ({ps}) {{") } else { format!("{pre}function{est} {f}({ps}) {{") });
        let v = std::mem::replace(&mut self.bucles, vec![]);
        let g = (self.en_gen, self.en_asinc, self.en_fun, self.en_final, self.this, self.prof);
        // Dentro de otra función solo se leen, y a veces se cambian, las de fuera.
        let (nv, nf, nn, ng) = (self.vars.clone(), self.fijas.clone(), self.funs.len(), self.gens.len());
        self.en_gen = gen_; self.en_asinc = asi; self.en_fun = true; self.en_final = false; self.prof = (self.prof / 2 + 1).min(3); if q != 1 { self.this = false }
        self.vars.extend(nombres);
        if self.vars.is_empty() { self.vars.push("g0".into()) }
        self.sangria += 1;
        let v0 = self.nombre("w");
        let e = self.ex(1);
        self.l(&format!("let {v0} = {e};"));
        self.vars.push(v0);
        self.l("if (--fuel < 0) return 0;");
        for _ in 0..2 + self.a.n(4) { let p = self.prof; self.prof = p.max(1); self.st(); self.prof = p }
        let e = self.ex(2);
        self.l(&format!("return {e};"));
        self.sangria -= 1;
        self.l(if q == 1 || expresion { "};" } else { "}" });
        self.vars = nv; self.fijas = nf; self.funs.truncate(nn); self.gens.truncate(ng);
        (self.en_gen, self.en_asinc, self.en_fun, self.en_final, self.this, self.prof) = g;
        self.bucles = v;
        if gen_ { self.gens.push((f.into(), k)) } else { self.funs.push((f.into(), k)) }
    }
    fn clase(&mut self) {
        let c = self.nombre("C");
        let base = if !self.clases.is_empty() && self.a.si(2) { let i = self.a.n(self.clases.len() as u32) as usize; Some(self.clases[i].clone()) } else { None };
        self.l(&format!("class {c}{} {{", base.as_ref().map(|b| format!(" extends {b}")).unwrap_or_default()));
        self.sangria += 1;
        let e = self.ex(1);
        if self.a.si(2) { self.l(&format!("p = {e};")) }
        if self.a.si(2) { self.l("#q = 4; get q() { return this.#q++; }") }
        if self.a.si(3) { let e = self.ex(1); self.l(&format!("static s = {e};")) }
        if self.a.si(2) || base.is_none() {
            self.l("constructor(x, y) {");
            self.sangria += 1;
            if base.is_some() { self.l("super(y, x);") }
            self.l("this.z = x; this.w = y;");
            self.sangria -= 1;
            self.l("}");
        }
        let g = (self.en_fun, self.this, self.prof);
        self.en_fun = true; self.this = true; self.prof = 2;
        self.l("m(u = 1) {");
        self.sangria += 1;
        self.l("if (--fuel < 0) return 0;");
        self.st();
        let e = self.ex(2);
        if base.is_some() && self.a.si(2) { self.l(&format!("return super.m(u) + n({e});")) } else { self.l(&format!("return {e};")) }
        self.sangria -= 1;
        self.l("}");
        let e = self.ex(2);
        if self.a.si(2) { self.l(&format!("get g() {{ return {e}; }}")) }
        (self.en_fun, self.this, self.prof) = g;
        self.sangria -= 1;
        self.l("}");
        self.clases.push(c);
    }
}

pub fn programa(sem: u64, clases: bool, asinc: bool) -> String {
    let mut g = G { a: Azar(sem.wrapping_mul(7919)), s: String::new(), sangria: 0, vars: vec!["g0".into()], fijas: vec![], funs: vec![], gens: vec![], clases: vec![], usa_clases: clases, asinc, n: 0, bucles: vec![], en_gen: false, en_asinc: false, en_fun: false, prof: 0, en_final: false, this: false };
    g.s.push_str("var fuel = 300, pasos = 0, g0 = 1, h = {};
function n(x) { x = typeof x === \"number\" ? x : typeof x === \"string\" ? x.length : x ? 1 : 0; return x !== x ? -7 : x > 1e6 || x < -1e6 ? 11 : x; }
function m(e) { return e instanceof Error ? e.name : e; }
function v(x) { return typeof x === \"object\" && x !== null || typeof x === \"function\" ? \"obj\" : typeof x === \"string\" ? JSON.stringify(x.slice(0, 60)) : Object.is(x, -0) ? \"-0\" : String(x); }
function t(k, x) { if (++pasos < 400) print(k, v(x)); if (pasos > 20000) throw \"fin\"; return x; }
function l(x) { return Array.isArray(x) ? x : [1, 2]; }
function o(x) { return x ? { x: x > 3 ? { y: x } : null } : undefined; }
function toma(g, k) { var r = 0; for (var x of g) { t(50, x); r = x; if (k-- <= 0) break; } return r; }
");
    for _ in 0..3 + g.a.n(4) {
        if g.usa_clases && g.a.si(2) { g.clase() } else { let f = g.nombre("f"); let q = g.a.n(3); g.fun(&f, q) }
    }
    g.l("try {");
    let k = 3 + g.a.n(6);
    g.bloque(k);
    g.l("} catch (e) { t(98, m(e)); }");
    for (f, k) in g.funs.clone() { let a: Vec<String> = (0..k).map(|i| (i * 2 + 1).to_string()).collect(); let _ = writeln!(g.s, "try {{ var r = {f}({}); if (r && r.then) r.then((x) => t(97, x), (e) => t(96, m(e))); else t(99, r); }} catch (e) {{ t(98, m(e)); }}", a.join(", ")); }
    g.s
}
