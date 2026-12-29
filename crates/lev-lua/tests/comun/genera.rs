//! Programas de Lua al azar que siempre acaban y anotan lo que hacen, en qué orden y con qué valores.

pub struct Azar(pub u64);
impl Azar {
    pub fn n(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 33) as usize % n
    }
}

#[derive(Clone, Copy, PartialEq)]
pub struct Dialecto {
    pub salta: bool,
    pub enteros: bool,
    pub bits: bool,
    pub cierra: bool,
    /// luna-core no sigue a Lua en `{ ..., k = v }` ni en `{ f(), [1] = v }`: los campos con clave, delante y sin repetir índice.
    pub aparte: bool,
}

/// Lo que usan todos los programas. `T` anota y devuelve; `gas` corta lo que se alarga.
pub const COMUN: &str = r##"
local reg, gas = {}, 1500
local function V(v)
    if type(v) == "number" then
        if v ~= v then return "nan" end
        return string.format("%.10g", v)
    elseif type(v) == "table" then
        local r = {}
        for i = 1, 6 do r[i] = type(v[i]) == "table" and "{}" or V(v[i]) end
        for _, k in ipairs { "a", "b", "c" } do r[#r + 1] = k .. "=" .. (type(v[k]) == "table" and "{}" or V(v[k])) end
        return "{" .. table.concat(r, ",") .. "}"
    elseif type(v) == "function" then
        return "f"
    end
    if type(v) == "string" and #v > 60 then return "#" .. #v end
    return tostring(v)
end
function T(n, ...)
    gas = gas - 1
    if gas < 0 then error("gas") end
    local r = { ... }
    for i = 1, select("#", ...) do r[i] = V((select(i, ...))) end
    reg[#reg + 1] = n .. ":" .. table.concat(r, ";")
    return ...
end
function P(f, ...)
    gas = gas - 1
    if gas < 0 then error("gas") end
    local r = { pcall(f, ...) }
    reg[#reg + 1] = "=" .. V(r[1]) .. (r[1] and V(r[2]) .. V(r[3]) or "")
end
function FIN() print(table.concat(reg, "\n")) end
O = { a = 1, b = "x", m = function(self, x, ...) T(900, x, ...) return x, self.a end }
function O:n(x) return T(901, self.a, x) end
"##;

pub struct Gen {
    pub r: Azar,
    d: Dialecto,
    o: String,
    /// Locales visibles y si se pueden asignar.
    vars: Vec<(String, bool)>,
    cuenta: usize,
    funcs: usize,
    bucle: Vec<Option<String>>,
    vararg: bool,
    hondo: usize,
}

impl Gen {
    pub fn programa(semilla: u64, d: Dialecto) -> String {
        let mut g = Gen { r: Azar(semilla | 1), d, o: String::new(), vars: vec![], cuenta: 0, funcs: 0, bucle: vec![], vararg: true, hondo: 0 };
        for _ in 0..3 + g.r.n(4) {
            g.funcion();
        }
        g.bloque(6);
        for i in 0..g.funcs {
            for _ in 0..3 {
                let a: Vec<String> = (0..g.r.n(4)).map(|_| g.cte()).collect();
                g.o += &format!("P(F{i}{}{})\n", if a.is_empty() { "" } else { ", " }, a.join(", "));
            }
        }
        format!("{COMUN}\nlocal function PRINCIPAL(...)\n{}end\nP(PRINCIPAL, 1, \"dos\")\nFIN()\n", g.o)
    }

    fn nueva(&mut self) -> String {
        self.cuenta += 1;
        // A veces se repite el nombre, para que unas tapen a otras.
        let v = if self.r.n(6) == 0 && !self.vars.is_empty() { self.vars[self.r.n(self.vars.len())].0.clone() } else { String::new() };
        // Los contadores de los bucles no se tapan: no acabarían.
        if v.starts_with(['x', 'p']) { v } else { format!("x{}", self.cuenta) }
    }

    fn funcion(&mut self) {
        let n = self.funcs;
        self.funcs += 1;
        self.o += &format!("function F{n}");
        self.resto_funcion(8);
    }

    /// Parámetros y cuerpo.
    fn resto_funcion(&mut self, tam: usize) {
        let (vars, bucle, va) = (self.vars.len(), std::mem::take(&mut self.bucle), self.vararg);
        let ps: Vec<String> = (0..self.r.n(4)).map(|i| format!("p{}_{i}", self.cuenta)).collect();
        self.cuenta += 1;
        self.vararg = self.r.n(3) == 0;
        let mut l = ps.clone();
        self.vars.extend(ps.into_iter().map(|p| (p, true)));
        if self.vararg {
            l.push("...".into());
        }
        self.o += &format!("({})\n", l.join(", "));
        self.bloque(tam);
        self.o += "end\n";
        self.vars.truncate(vars);
        self.bucle = bucle;
        self.vararg = va;
    }

    fn bloque(&mut self, tam: usize) {
        let n = self.vars.len();
        self.hondo += 1;
        let k = 1 + self.r.n(tam.max(1));
        for _ in 0..k {
            self.sentencia(tam * 2 / 3);
        }
        if self.r.n(5) == 0 {
            self.salida();
        }
        self.hondo -= 1;
        self.vars.truncate(n);
    }

    fn salida(&mut self) {
        match self.r.n(3) {
            0 if !self.bucle.is_empty() => self.o += "do break end\n",
            1 if self.d.salta && matches!(self.bucle.last(), Some(Some(_))) => {
                let Some(Some(l)) = self.bucle.last() else { return };
                self.o += &format!("goto {l}\n");
            }
            _ => {
                let v: Vec<String> = (0..self.r.n(3)).map(|_| self.exp(2)).collect();
                self.o += &format!("do return {} end\n", v.join(", "));
            }
        }
    }

    fn asignable(&mut self) -> String {
        let l: Vec<String> = self.vars.iter().enumerate().filter(|(i, v)| v.1 && !self.vars[i + 1..].iter().any(|w| w.0 == v.0)).map(|x| x.1.0.clone()).collect();
        match self.r.n(6) {
            0 => format!("G{}", self.r.n(3)),
            1 => format!("O.{}", ["a", "b", "c"][self.r.n(3)]),
            2 => format!("O[{}]", self.exp(1)),
            _ if !l.is_empty() => l[self.r.n(l.len())].clone(),
            _ => "G1".into(),
        }
    }

    fn cuerpo_bucle(&mut self, tam: usize) {
        self.cuenta += 1;
        let l = (self.d.salta && self.r.n(3) == 0).then(|| format!("sigue{}", self.cuenta));
        self.bucle.push(l.clone());
        self.bloque(tam);
        if let Some(l) = l {
            self.o += &format!("::{l}::\n");
        }
        self.bucle.pop();
    }

    fn sentencia(&mut self, tam: usize) {
        if self.hondo > 7 {
            return;
        }
        match self.r.n(22) {
            0..=3 => {
                let n = 1 + self.r.n(3);
                let e: Vec<String> = (0..self.r.n(n + 2)).map(|_| self.exp(3)).collect();
                let vs: Vec<String> = (0..n).map(|_| self.nueva()).collect();
                self.o += &format!("local {}{}{}\n", vs.join(", "), if e.is_empty() { "" } else { " = " }, e.join(", "));
                self.vars.extend(vs.into_iter().map(|v| (v, true)));
            }
            4..=6 => {
                let n = if self.r.n(4) == 0 { 2 + self.r.n(2) } else { 1 };
                let v: Vec<String> = (0..n).map(|_| self.asignable()).collect();
                let e: Vec<String> = (0..1 + self.r.n(n + 1)).map(|_| self.exp(3)).collect();
                self.o += &format!("{} = {}\n", v.join(", "), e.join(", "));
            }
            7..=8 => {
                self.cuenta += 1;
                let e = self.exp(2);
                self.o += &format!("T({}, {e})\n", self.cuenta);
            }
            9..=11 if tam > 0 => {
                let c = self.cond(3);
                self.o += &format!("if {c} then\n");
                self.bloque(tam);
                for _ in 0..self.r.n(3) {
                    let c = self.cond(2);
                    self.o += &format!("elseif {c} then\n");
                    self.bloque(tam);
                }
                if self.r.n(2) == 0 {
                    self.o += "else\n";
                    self.bloque(tam);
                }
                self.o += "end\n";
            }
            12 if tam > 0 => {
                self.cuenta += 1;
                let i = format!("i{}", self.cuenta);
                let c = self.cond(2);
                self.o += &format!("local {i} = 0\nwhile {i} < {} and {c} do\n{i} = {i} + 1\n", 1 + self.r.n(4));
                self.vars.push((i, false));
                self.cuerpo_bucle(tam);
                self.o += "end\n";
            }
            13 if tam > 0 => {
                self.cuenta += 1;
                let i = format!("i{}", self.cuenta);
                self.o += &format!("local {i} = 0\nrepeat\n{i} = {i} + 1\n");
                self.vars.push((i.clone(), false));
                let n = self.vars.len();
                // Sin salto a la etiqueta: entraría en el ámbito de las locales que ve la condición.
                self.bucle.push(None);
                for _ in 0..1 + self.r.n(3) {
                    self.sentencia(tam / 2);
                }
                self.bucle.pop();
                let c = self.cond(2);
                self.o += &format!("until {i} > {} or {c}\n", self.r.n(4));
                self.vars.truncate(n);
            }
            14 if tam > 0 => {
                self.cuenta += 1;
                let i = format!("i{}", self.cuenta);
                let (a, b) = (self.r.n(4), self.r.n(6));
                let paso = [", 1", "", ", 2", ", -1"][self.r.n(4)];
                self.o += &format!("for {i} = {a}, {b}{paso} do\n");
                let n = self.vars.len();
                self.vars.push((i, false));
                self.cuerpo_bucle(tam);
                self.vars.truncate(n);
                self.o += "end\n";
            }
            15 if tam > 0 => {
                self.cuenta += 1;
                let (i, v) = (format!("k{}", self.cuenta), format!("v{}", self.cuenta));
                let t = self.tabla(2);
                self.o += &format!("for {i}, {v} in ipairs({t}) do\n");
                let n = self.vars.len();
                self.vars.extend([(i, false), (v, false)]);
                self.cuerpo_bucle(tam);
                self.vars.truncate(n);
                self.o += "end\n";
            }
            16 if tam > 0 => {
                self.o += "do\n";
                self.bloque(tam);
                self.o += "end\n";
            }
            17 if tam > 1 => {
                // Función que comparte variables con lo que la rodea.
                let v = self.nueva();
                self.o += &format!("local function {v}");
                self.vars.push((v.clone(), false));
                self.resto_funcion(tam / 2);
                self.cuenta += 1;
                self.o += &format!("if gas_{} then {v}(1, 2) end\n", self.cuenta);
                let e = self.exp(1);
                self.o += &format!("P({v}, {e})\n");
            }
            18 => {
                let l: Vec<String> = self.vars.iter().enumerate().filter(|(i, v)| v.1 && !self.vars[i + 1..].iter().any(|w| w.0 == v.0)).map(|x| x.1.0.clone()).collect();
                if let Some(v) = (!l.is_empty()).then(|| l[self.r.n(l.len())].clone()) {
                    let e = self.exp(2).replace("...", "2");
                    self.o += &format!("local h{0} = function(a) {v} = {e} return {v}, a end\nP(h{0}, 3)\n", self.cuenta);
                    self.vars.push((format!("h{}", self.cuenta), false));
                    self.cuenta += 1;
                }
            }
            19 => {
                let e = self.exp(2);
                self.o += &["O:n(", "O:m(1, ", "P(F0, "][self.r.n(3)].to_string();
                self.o += &format!("{e})\n");
            }
            20 if self.d.cierra && tam > 0 => {
                self.cuenta += 1;
                let e = self.exp(1).replace("...", "2");
                self.o += &format!("do\nlocal c{0} <close> = setmetatable({{}}, {{ __close = function() T({0}, {e}) end }})\n", self.cuenta);
                self.bloque(tam);
                self.o += "end\n";
            }
            _ if self.r.n(5) == 0 => {
                let c = self.cond(1);
                self.o += &format!("if {c} then\n");
                self.salida();
                self.o += "end\n";
            }
            _ => {}
        }
    }

    fn cte(&mut self) -> String {
        match self.r.n(12) {
            0 => "nil".into(),
            1 => "true".into(),
            2 => "false".into(),
            3 => "\"s\"".into(),
            4 => "\"a\\n\\0z\\200é\"".into(),
            5 => "2.5".into(),
            6 => "-1".into(),
            7 => "300".into(),
            8 => "1e20".into(),
            n => (n - 8).to_string(),
        }
    }

    fn exp(&mut self, h: usize) -> String {
        if h == 0 {
            return if !self.vars.is_empty() && self.r.n(3) > 0 { self.vars[self.r.n(self.vars.len())].0.clone() } else { self.cte() };
        }
        match self.r.n(17) {
            0..=2 => self.exp(0),
            3 => format!("{} or {}", self.prim(h - 1), self.prim(h - 1)),
            4 => format!("{} and {}", self.prim(h - 1), self.prim(h - 1)),
            5 => format!("{} and {} or {}", self.cond(h - 1), self.prim(h - 1), self.prim(h - 1)),
            6 | 7 => self.num(h),
            8 => self.cond(h),
            9 => self.tabla(h),
            10 => {
                self.cuenta += 1;
                let c = self.cuenta;
                format!("T({c}, {})", self.exp(h - 1))
            }
            11 => format!("(T({}, {}))", 1000 + self.r.n(1000), self.exp(h - 1)),
            12 => format!("V0({}) .. {} .. V0({})", self.exp(h - 1), ["1", "\"-\"", "2.5"][self.r.n(3)], self.exp(h - 1)).replace("V0", "V"),
            13 => ["O.a", "O.b", "G1", "G2", "O[1]", "#\"abc\""][self.r.n(6)].into(),
            14 => format!("O:m({}, {})", self.exp(h - 1), self.exp(h - 1)),
            15 if self.vararg => ["...", "(...)", "select(\"#\", ...)"][self.r.n(3)].into(),
            16 => {
                let e = self.exp(h - 1);
                format!("(function(z) return z, {e} end)(1)").replace("...", "2")
            }
            _ => self.exp(h - 1),
        }
    }

    fn prim(&mut self, h: usize) -> String {
        format!("({})", self.exp(h))
    }

    /// Un número, salvo que falle: `N` evita la mayoría de los errores.
    fn num(&mut self, h: usize) -> String {
        let a = if self.r.n(3) == 0 { self.r.n(9).to_string() } else { format!("(tonumber({}) or 1)", self.exp(h.saturating_sub(1))) };
        let c = if self.r.n(2) == 0 { ["1", "3", "2.5", "300", "-7", "0"][self.r.n(6)].to_string() } else { format!("(tonumber({}) or 2)", self.exp(h.saturating_sub(1))) };
        let mut o = vec!["+", "-", "*", "/", "%", "^", "-", "+"];
        if self.d.enteros {
            o.push("//");
        }
        if self.d.bits && self.r.n(4) == 0 {
            let (a, c) = (self.r.n(99), self.r.n(9));
            let v = format!("(math.floor(tonumber({}) or 5) % 1000)", self.exp(0));
            return ["(A & V)", "(V | A)", "(V ~ C)", "(V << C)", "(V >> C)", "(A >> C)", "(C << V % 9)", "~V", "(V & A | C)"][self.r.n(9)].replace('A', &a.to_string()).replace('C', &c.to_string()).replace('V', &v);
        }
        let s = o[self.r.n(o.len())];
        let t = format!("{a} {s} {c}");
        match self.r.n(5) {
            0 => format!("-({t})"),
            1 => format!("({t}) - {}", self.r.n(200)),
            2 => format!("{} - ({t})", self.r.n(200)),
            _ => format!("({t})"),
        }
    }

    fn cond(&mut self, h: usize) -> String {
        if h == 0 {
            return self.exp(0);
        }
        match self.r.n(10) {
            0 => format!("not ({})", self.cond(h - 1)),
            1 | 2 => format!("({}) and ({})", self.cond(h - 1), self.cond(h - 1)),
            3 | 4 => format!("({}) or ({})", self.cond(h - 1), self.cond(h - 1)),
            5 | 6 => format!("{} {} {}", self.num(h - 1), ["<", "<=", ">", ">="][self.r.n(4)], self.num(h - 1)),
            7 | 8 => format!("{} {} {}", self.prim(h - 1), ["==", "~="][self.r.n(2)], self.prim(0)),
            _ => self.exp(h - 1),
        }
    }

    fn tabla(&mut self, h: usize) -> String {
        let n = if self.r.n(12) == 0 { 55 } else { self.r.n(5) };
        let mas = if self.d.aparte { 90 } else { 0 };
        let mut v: Vec<(bool, String)> = (0..n)
            .map(|_| match self.r.n(6) {
                0 => (false, format!("{} = {}", ["a", "b", "c"][self.r.n(3)], self.exp(h.saturating_sub(1)))),
                1 if n < 50 => (false, format!("[{}] = {}", self.r.n(6) + mas, self.exp(h.saturating_sub(1)))),
                _ => (true, self.exp(if n > 50 { 0 } else { h.saturating_sub(1) })),
            })
            .collect();
        if self.d.aparte {
            v.sort_by_key(|x| x.0);
        }
        format!("{{ {} }}", v.into_iter().map(|x| x.1).collect::<Vec<_>>().join(", "))
    }
}
