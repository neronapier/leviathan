//! Código intermedio de los Blueprints: de los bytes a sentencias en texto. Lo que se guarda en el archivo
//! y lo que ocupa en memoria no miden lo mismo; los saltos cuentan en memoria, así que se llevan las dos cuentas.
use super::paquete::Paquete;
use crate::util::*;

/// Diferencias entre versiones que el código no dice de sí mismo.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Perfil {
    /// Las propiedades se citan por su ruta y no por su número (4.25).
    pub ruta: bool,
    /// Los vectores usan números dobles (5.0).
    pub doble: bool,
}
#[derive(Clone, Debug, PartialEq)]
pub enum Que {
    Hace(String),
    /// Llamada al grafo de eventos con el punto de entrada conocido.
    Grafo(u32, String),
    Salta(u32),
    SaltaNo(u32, String),
    Apila(u32),
    Saca,
    SacaNo(String),
    Calcula(String),
    Devuelve(String),
    Nada,
    Fin,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Sentencia {
    pub pos: u32,
    pub que: Que,
    /// Dónde sigue una acción que tarda, cuando termina.
    pub luego: Vec<u32>,
}
/// Expresión ya escrita y si necesita paréntesis dentro de otra.
struct X {
    t: String,
    suelta: bool,
}
fn x(t: impl Into<String>) -> X {
    X { t: t.into(), suelta: true }
}
struct Lee<'a, 'b> {
    p: &'a Paquete<'b>,
    l: Lector<'a>,
    perfil: Perfil,
    /// Posición en memoria.
    m: usize,
    luego: Vec<u32>,
    grafo: Option<u32>,
    /// La llamada que sigue es sobre otro objeto.
    ajena: bool,
}
const HONDO: usize = 250;

pub fn sentencias(p: &Paquete, b: &[u8], memoria: usize, perfil: Perfil) -> Res<Vec<Sentencia>> {
    let mut l = Lee { p, l: Lector::nuevo(b, false), perfil, m: 0, luego: vec![], grafo: None, ajena: false };
    let mut v = vec![];
    while l.l.queda() > 0 {
        let pos = l.m as u32;
        let que = l.una().map_err(|e| format!("en {pos}: {e}"))?;
        v.push(Sentencia { pos, que, luego: std::mem::take(&mut l.luego) });
    }
    if l.m != memoria { Err(format!("ocupa {} en memoria y no {memoria}", l.m)) } else { Ok(v) }
}
/// Texto entre comillas con sus escapes.
pub fn comillas(t: &str) -> String {
    format!("{t:?}")
}
fn real(n: f64, simple: bool) -> String {
    if simple { format!("{:?}", n as f32) } else { format!("{n:?}") }
}
/// Los nombres de los Blueprints admiten espacios y signos: entonces van entre acentos graves.
pub fn ident(n: &str) -> String {
    if !n.is_empty() && n.chars().all(|c| c.is_alphanumeric() || c == '_') { n.into() } else { format!("`{}`", n.replace(['`', '\n'], "_")) }
}
/// Nombre de una clase o biblioteca, sin el prefijo de su objeto por omisión.
pub fn limpio(n: &str) -> &str {
    let n = n.strip_prefix("Default__").unwrap_or(n);
    n.strip_suffix("_C").unwrap_or(n)
}
/// Operadores que el editor muestra como nodos y que en código son funciones de biblioteca.
fn operador(f: &str) -> Option<&'static str> {
    if matches!(f, "BooleanAND" | "BooleanOR" | "BooleanXOR") {
        return Some(match f { "BooleanAND" => "&&", "BooleanOR" => "||", _ => "!=" });
    }
    let (a, tipos) = f.split_once('_')?;
    // Solo los de dos números iguales: los de vectores o textos pueden tener más argumentos o tolerancia.
    if !["IntInt", "FloatFloat", "DoubleDouble", "ByteByte", "Int64Int64", "ObjectObject", "BoolBool", "NameName", "ClassClass"].contains(&tipos) {
        return None;
    }
    Some(match a {
        "Add" => "+", "Subtract" => "-", "Multiply" => "*", "Divide" => "/",
        "Less" => "<", "LessEqual" => "<=", "Greater" => ">", "GreaterEqual" => ">=", "EqualEqual" => "==", "NotEqual" => "!=",
        _ => return None,
    })
}
fn llamada(dueno: &str, f: &str, mut a: Vec<X>) -> X {
    let dentro = |x: &X| if x.suelta { x.t.clone() } else { format!("({})", x.t) };
    if let ([a, b], Some(o)) = (&a[..], operador(f)) {
        return X { t: format!("{} {o} {}", dentro(a), dentro(b)), suelta: false };
    }
    if f == "Not_PreBool" && a.len() == 1 {
        return x(format!("!{}", dentro(&a.remove(0))));
    }
    let a: Vec<String> = a.into_iter().map(|x| x.t).collect();
    let f = ident(f);
    x(if dueno.is_empty() { format!("{f}({})", a.join(", ")) } else { format!("{dueno}.{f}({})", a.join(", ")) })
}
impl Lee<'_, '_> {
    fn u8(&mut self) -> Res<u8> { self.m += 1; self.l.u8() }
    fn u32(&mut self) -> Res<u32> { self.m += 4; self.l.u32() }
    fn i32(&mut self) -> Res<i32> { self.m += 4; self.l.i32() }
    fn real(&mut self) -> Res<String> {
        if self.perfil.doble { self.m += 8; self.l.f64().map(|n| real(n, false)) } else { self.m += 4; self.l.f32().map(|n| real(n as f64, true)) }
    }
    fn reales(&mut self, n: usize) -> Res<String> {
        (0..n).map(|_| self.real()).collect::<Res<Vec<_>>>().map(|v| v.join(", "))
    }
    fn nombre(&mut self) -> Res<String> {
        self.m += 12;
        self.p.nombre_en(&mut self.l)
    }
    fn objeto(&mut self) -> Res<i32> {
        self.m += 8;
        let i = self.l.i32()?;
        if self.p.vale(i) { Ok(i) } else { Err("referencia inexistente".into()) }
    }
    fn propiedad(&mut self) -> Res<String> {
        self.m += 8;
        if !self.perfil.ruta {
            let i = self.l.i32()?;
            return if self.p.vale(i) { Ok(ident(self.p.nombre_de(i))) } else { Err("referencia inexistente".into()) };
        }
        let n = self.l.cuenta(8)?;
        let v = (0..n).map(|_| self.p.nombre_en(&mut self.l)).collect::<Res<Vec<_>>>()?;
        if !self.p.vale(self.l.i32()?) {
            return Err("referencia inexistente".into());
        }
        // La ruta va de dentro afuera.
        Ok(v.iter().rev().map(|n| ident(n)).collect::<Vec<_>>().join("."))
    }
    fn letras(&mut self) -> Res<String> {
        let t = self.l.cadena0()?;
        self.m += t.len() + 1;
        Ok(t)
    }
    fn anchas(&mut self) -> Res<String> {
        let mut v = vec![];
        loop {
            self.m += 2;
            match self.l.u16()? { 0 => return Ok(String::from_utf16_lossy(&v)), c => v.push(c) }
        }
    }
    /// Un objeto como valor: su clase y su ruta.
    fn cita(&self, i: i32) -> String {
        match i { 0 => "None".into(), i => format!("{}'{}'", self.p.clase_de(i), self.p.ruta_de(i)) }
    }
    /// Expresiones hasta la marca `fin`.
    fn hasta(&mut self, fin: u8, h: usize) -> Res<Vec<X>> {
        let mut v = vec![];
        loop {
            if self.l.b.get(self.l.i) == Some(&fin) {
                self.u8()?;
                return Ok(v);
            }
            v.push(self.expr(h + 1)?);
        }
    }
    fn textos(&mut self, fin: u8, h: usize) -> Res<String> {
        Ok(self.hasta(fin, h)?.into_iter().map(|x| x.t).collect::<Vec<_>>().join(", "))
    }
    fn una(&mut self) -> Res<Que> {
        let c = *self.l.b.get(self.l.i).ok_or("código truncado")?;
        let simple = |s: &mut Self| s.u8().map(|_| ());
        Ok(match c {
            0x04 => { simple(self)?; let v = self.expr(0)?.t; Que::Devuelve(v) }
            0x06 => { simple(self)?; Que::Salta(self.u32()?) }
            0x07 => { simple(self)?; let d = self.u32()?; Que::SaltaNo(d, self.expr(0)?.t) }
            0x4c => { simple(self)?; Que::Apila(self.u32()?) }
            0x4d => { simple(self)?; Que::Saca }
            0x4e => { simple(self)?; Que::Calcula(self.expr(0)?.t) }
            0x4f => { simple(self)?; Que::SacaNo(self.expr(0)?.t) }
            0x53 => { simple(self)?; Que::Fin }
            // Marcas para el depurador del editor.
            0x0b | 0x50 | 0x5a | 0x5e => { simple(self)?; Que::Nada }
            0x6a => { simple(self)?; if self.u8()? == 4 { self.nombre()?; } Que::Nada }
            _ => {
                self.grafo = None;
                let t = self.expr(0)?.t;
                match self.grafo.take() { Some(n) => Que::Grafo(n, t), None => Que::Hace(t) }
            }
        })
    }
    fn asigna(&mut self, h: usize) -> Res<X> {
        let (a, b) = (self.expr(h)?, self.expr(h)?);
        Ok(X { t: format!("{} = {}", a.t, b.t), suelta: false })
    }
    fn expr(&mut self, h: usize) -> Res<X> {
        if h > HONDO {
            return Err("expresión demasiado anidada".into());
        }
        let h = h + 1;
        let c = self.u8()?;
        Ok(match c {
            0x00 | 0x01 | 0x48 | 0x6c => x(self.propiedad()?),
            0x02 => x(format!("Default.{}", self.propiedad()?)),
            0x09 => { let n = { self.m += 2; self.l.u16()? }; self.u8()?; x(format!("assert({}) /* línea {n} */", self.expr(h)?.t)) }
            0x0b => x(""),
            0x0c => { self.i32()?; x("") }
            0x0f => { self.propiedad()?; self.asigna(h)? }
            0x11 => { let p = self.propiedad()?; x(format!("{p} /* bit */ {}", self.u8()?)) }
            0x14 | 0x43 | 0x44 | 0x5f | 0x60 => self.asigna(h)?,
            0x64 => { let p = self.propiedad()?; let v = self.expr(h)?; X { t: format!("{p} = {}", v.t), suelta: false } }
            0x12 | 0x19 | 0x1a => {
                let o = self.expr(h)?;
                self.u32()?;
                self.propiedad()?;
                self.ajena = true;
                let e = self.expr(h);
                self.ajena = false;
                let e = e?;
                // Las bibliotecas se llaman a través de su objeto por omisión, que no aporta nada.
                x(if o.suelta { format!("{}.{}", o.t, e.t) } else { format!("({}).{}", o.t, e.t) })
            }
            0x13 | 0x2e | 0x52 | 0x54 | 0x55 => { let t = self.objeto()?; let n = limpio(self.p.nombre_de(t)).to_string(); x(format!("Cast<{n}>({})", self.expr(h)?.t)) }
            0x17 => x("self"),
            0x18 => { self.u32()?; self.expr(h)? }
            0x1b | 0x45 => { let f = self.nombre()?; let a = self.hasta(0x16, h)?; llamada("", &f, a) }
            0x1c | 0x46 | 0x68 => {
                let f = self.objeto()?;
                let i = self.l.i;
                let ajena = std::mem::take(&mut self.ajena);
                let a = self.hasta(0x16, h)?;
                let (n, d) = (self.p.nombre_de(f).to_string(), limpio(self.p.dueno_de(f)).to_string());
                if n.starts_with("ExecuteUbergraph") {
                    // El punto de entrada es el único argumento.
                    let b = &self.l.b[i..];
                    self.grafo = match b.first() { Some(0x1d) => le32(b, 1).ok(), Some(0x25) => Some(0), Some(0x26) => Some(1), Some(0x2c) => b.get(1).map(|x| *x as u32), _ => None };
                }
                // Con otra función del mismo nombre en este paquete, esta es la de la clase madre.
                let madre = c != 0x68 && !ajena && self.p.exporta.iter().enumerate().any(|(i, e)| i as i32 + 1 != f && e.nombre == n && self.p.nombre_de(e.clase) == "Function");
                llamada(if c == 0x68 { &d } else if madre { "Super" } else { "" }, &n, a)
            }
            0x63 => { let f = self.objeto()?; let d = self.expr(h)?.t; let a = self.textos(0x16, h)?; let _ = f; x(format!("{d}.Broadcast({a})")) }
            0x1d => x(self.i32()?.to_string()),
            0x1e => { self.m += 4; x(real(self.l.f32()? as f64, true)) }
            0x1f => x(comillas(&self.letras()?)),
            0x34 => x(comillas(&self.anchas()?)),
            0x20 => { let i = self.objeto()?; let n = self.p.nombre_de(i); x(if n.starts_with("Default__") { limpio(n).to_string() } else { self.cita(i) }) }
            0x21 => x(format!("'{}'", self.nombre()?)),
            0x22 => x(format!("Rotator({})", self.reales(3)?)),
            0x23 => x(format!("Vector({})", self.reales(3)?)),
            0x41 => { self.m += 12; let v = [self.l.f32()?, self.l.f32()?, self.l.f32()?]; x(format!("Vector3f({:?}, {:?}, {:?})", v[0], v[1], v[2])) }
            0x2b => x(format!("Transform({})", self.reales(10)?)),
            0x24 | 0x2c => x(self.u8()?.to_string()),
            0x25 => x("0"),
            0x26 => x("1"),
            0x27 => x("true"),
            0x28 => x("false"),
            0x29 => match self.u8()? {
                0 => x("Text()"),
                1 => { let v = [self.expr(h)?.t, self.expr(h)?.t, self.expr(h)?.t]; x(format!("Text({}) /* clave {}, espacio {} */", v[0], v[1], v[2])) }
                2 | 3 => x(format!("Text({})", self.expr(h)?.t)),
                4 => { self.objeto()?; let v = [self.expr(h)?.t, self.expr(h)?.t]; x(format!("TextoDeTabla({}, {})", v[0], v[1])) }
                255 => x("Text()"),
                n => return Err(format!("texto de clase {n} desconocida")),
            },
            0x2a | 0x2d => x("None"),
            0x2f => {
                let s = self.objeto()?;
                self.i32()?;
                let n = limpio(self.p.nombre_de(s)).to_string();
                let v = self.textos(0x30, h)?;
                x(if n == "LatentActionInfo" && let Some(p) = self.luego.last() { format!("LatentActionInfo(al_terminar: L_{p})") } else { format!("{n}({v})") })
            }
            0x31 => { let a = self.expr(h)?.t; let v = self.textos(0x32, h)?; X { t: format!("{a} = [{v}]"), suelta: false } }
            0x39 => { let a = self.expr(h)?.t; self.i32()?; let v = self.textos(0x3a, h)?; X { t: format!("{a} = {{{v}}}"), suelta: false } }
            0x3b => { let a = self.expr(h)?.t; self.i32()?; let v = self.hasta(0x3c, h)?; X { t: format!("{a} = {}", mapa(v)), suelta: false } }
            0x33 => x(format!("&{}", self.propiedad()?)),
            0x35 => { self.m += 8; x(self.l.i64()?.to_string()) }
            0x36 => { self.m += 8; x(self.l.u64()?.to_string()) }
            0x37 => { self.m += 8; x(real(self.l.f64()?, false)) }
            0x38 => { let t = self.u8()?; let v = self.expr(h)?; match t { 0 | 0x46 => x(format!("Interface({})", v.t)), 1 | 2 | 0x47 | 0x49 => x(format!("bool({})", v.t)), 3 => x(format!("float({})", v.t)), 4 => x(format!("double({})", v.t)), n => x(format!("convierte_{n}({})", v.t)) } }
            0x3d => { self.propiedad()?; self.i32()?; x(format!("{{{}}}", self.textos(0x3e, h)?)) }
            0x3f => { self.propiedad()?; self.propiedad()?; self.i32()?; let v = self.hasta(0x40, h)?; x(mapa(v)) }
            0x65 => { self.propiedad()?; self.i32()?; x(format!("[{}]", self.textos(0x66, h)?)) }
            0x42 => { let p = self.propiedad()?; let e = self.expr(h)?; x(format!("{}.{p}", e.t)) }
            0x4b => x(format!("Evento('{}')", self.nombre()?)),
            0x51 => self.expr(h)?,
            0x5b => { let p = self.u32()?; self.luego.push(p); x(format!("L_{p}")) }
            0x5c => { let a = self.expr(h)?.t; let b = self.expr(h)?.t; x(format!("{a}.Add({b})")) }
            0x62 => { let a = self.expr(h)?.t; let b = self.expr(h)?.t; x(format!("{a}.Remove({b})")) }
            0x5d => x(format!("{}.Clear()", self.expr(h)?.t)),
            0x61 => { let f = self.nombre()?; let d = self.expr(h)?.t; let o = self.expr(h)?.t; x(format!("{d}.Bind({o}, '{f}')")) }
            0x67 | 0x6d => { let t = self.expr(h)?.t; x(format!("{}({t})", if c == 0x67 { "Ruta" } else { "Campo" })) }
            0x69 => {
                self.m += 2;
                let n = self.l.u16()?;
                self.u32()?;
                let v = self.expr(h)?.t;
                let mut t = format!("switch({v}){{");
                for _ in 0..n {
                    let k = self.expr(h)?.t;
                    self.u32()?;
                    t += &format!("{k}: {}, ", self.expr(h)?.t);
                }
                x(format!("{t}default: {}}}", self.expr(h)?.t))
            }
            0x6b => { let a = self.expr(h)?.t; let b = self.expr(h)?.t; x(format!("{a}[{b}]")) }
            0x70 => { let n = self.i32()?; self.u32()?; let v = self.textos(0x72, h)?; x(format!("transacción_{n}({v})")) }
            0x71 => { let n = self.i32()?; self.u8()?; x(format!("fin_transacción_{n}()")) }
            c => return Err(format!("instrucción 0x{c:02x} desconocida")),
        })
    }
}
fn mapa(v: Vec<X>) -> String {
    let v: Vec<String> = v.chunks(2).map(|c| c.iter().map(|x| &*x.t).collect::<Vec<_>>().join(": ")).collect();
    format!("{{{}}}", v.join(", "))
}
