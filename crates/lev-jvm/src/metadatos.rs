//! Anotación `@kotlin.Metadata`: nombres de parámetros, propiedades y nulabilidad del código Kotlin original.
//! Se recupera la declaración de cada clase, función y propiedad, que se muestra como comentario.
use crate::modelo::*;
use crate::tipos::Nom;
use std::collections::HashMap;

/// Tope de lo que se escribe por declaración y de anidamiento de tipos.
const MAX_TEXTO: usize = 2000;
const MAX_PROF: u32 = 24;

/// Mensaje de Protocol Buffers: campos en orden, sin interpretar.
struct Msj<'a>(Vec<(u32, Valor<'a>)>);
#[derive(Clone, Copy)]
enum Valor<'a> {
    N(u64),
    B(&'a [u8]),
}

fn varint(b: &[u8], p: &mut usize) -> Option<u64> {
    let mut r = 0u64;
    for i in 0..10 {
        let x = *b.get(*p)?;
        *p += 1;
        r |= ((x & 0x7f) as u64) << (7 * i).min(63);
        if x & 0x80 == 0 {
            return Some(r);
        }
    }
    None
}

impl<'a> Msj<'a> {
    fn leer(b: &'a [u8]) -> Option<Msj<'a>> {
        let (mut p, mut v) = (0, vec![]);
        while p < b.len() {
            let k = varint(b, &mut p)?;
            let n = u32::try_from(k >> 3).ok()?;
            let mut toma = |l: usize| {
                let f = p.checked_add(l)?;
                let r = b.get(p..f)?;
                p = f;
                Some(r)
            };
            let x = match k & 7 {
                0 => Valor::N(varint(b, &mut p)?),
                1 => Valor::B(toma(8)?),
                2 => {
                    let l = varint(b, &mut p)?;
                    let f = p.checked_add(usize::try_from(l).ok()?)?;
                    let r = b.get(p..f)?;
                    p = f;
                    Valor::B(r)
                }
                5 => Valor::B(toma(4)?),
                _ => return None,
            };
            v.push((n, x));
        }
        Some(Msj(v))
    }
    fn n(&self, k: u32) -> Option<u64> {
        self.0.iter().rev().find_map(|x| if let (true, Valor::N(v)) = (x.0 == k, x.1) { Some(v) } else { None })
    }
    fn todos(&self, k: u32) -> impl Iterator<Item = &'a [u8]> + '_ {
        self.0.iter().filter_map(move |x| if let (true, Valor::B(v)) = (x.0 == k, x.1) { Some(v) } else { None })
    }
    fn m(&self, k: u32) -> Option<Msj<'a>> {
        self.todos(k).next().and_then(Msj::leer)
    }
    /// Enteros repetidos, sueltos o empaquetados.
    fn ns(&self, k: u32) -> Vec<u64> {
        let mut v = vec![];
        for x in self.0.iter().filter(|x| x.0 == k) {
            match x.1 {
                Valor::N(n) => v.push(n),
                Valor::B(b) => {
                    let mut p = 0;
                    while let Some(n) = varint(b, &mut p) {
                        v.push(n);
                    }
                }
            }
        }
        v
    }
}

/// `d1` guarda los bytes en cadenas: uno por carácter, o de siete en siete bits en las versiones antiguas.
fn bytes(d1: &[Vec<u16>]) -> Vec<u8> {
    let mut v: Vec<u8> = d1.iter().flatten().map(|c| *c as u8).collect();
    let marca = d1.iter().flatten().next().copied();
    if matches!(marca, Some(0 | 0xffff)) {
        v.remove(0);
    }
    if marca == Some(0) {
        return v;
    }
    let mut o = Vec::with_capacity(v.len() * 7 / 8);
    let (mut acum, mut n) = (0u32, 0);
    for b in v {
        acum |= ((b.wrapping_sub(1) & 0x7f) as u32) << n;
        n += 7;
        if n >= 8 {
            o.push(acum as u8);
            acum >>= 8;
            n -= 8;
        }
    }
    o
}

const FIJAS: &[&str] = &[
    "Any", "Nothing", "Unit", "Throwable", "Number", "Byte", "Double", "Float", "Int", "Long", "Short", "Boolean", "Char", "CharSequence", "String",
    "Comparable", "Enum", "Array", "ByteArray", "DoubleArray", "FloatArray", "IntArray", "LongArray", "ShortArray", "BooleanArray", "CharArray",
    "Cloneable", "Annotation", "Iterable", "MutableIterable", "Collection", "MutableCollection", "List", "MutableList", "Set", "MutableSet", "Map",
    "MutableMap", "Map.Entry", "MutableMap.MutableEntry", "Iterator", "MutableIterator", "ListIterator", "MutableListIterator",
];

#[derive(Default, Clone)]
struct Registro {
    fija: Option<usize>,
    oper: u64,
    trozo: Vec<u64>,
    cambio: Vec<u64>,
    texto: Option<String>,
}

struct Lee<'a> {
    d2: &'a [String],
    regs: Vec<Registro>,
    tipos: Vec<Msj<'a>>,
    /// Desde este índice los tipos de la tabla admiten nulo.
    nulos: Option<u64>,
    vars: HashMap<u64, String>,
}

/// Texto que puede ir en un comentario de Java.
fn limpio(s: &str) -> String {
    s.chars().map(|c| if c.is_control() || c == '\\' { '?' } else { c }).take(MAX_TEXTO).collect()
}

impl<'a> Lee<'a> {
    fn texto(&self, i: u64) -> Option<String> {
        let i = usize::try_from(i).ok()?;
        let vacio = Registro::default();
        let r = self.regs.get(i).unwrap_or(&vacio);
        let mut s = match (&r.texto, r.fija.and_then(|f| FIJAS.get(f))) {
            (Some(t), _) => t.clone(),
            (_, Some(f)) => format!("kotlin/{f}"),
            _ => self.d2.get(i)?.clone(),
        };
        if let [a, b, ..] = r.trozo[..] {
            let c: Vec<char> = s.chars().collect();
            if a <= b && b <= c.len() as u64 {
                s = c[a as usize..b as usize].iter().collect();
            }
        }
        if let [a, b, ..] = r.cambio[..] {
            if let (Some(a), Some(b)) = (u32::try_from(a).ok().and_then(char::from_u32), u32::try_from(b).ok().and_then(char::from_u32)) {
                s = s.replace(a, &b.to_string());
            }
        }
        if r.oper == 2 && s.len() >= 2 {
            s = s.strip_prefix('L').and_then(|x| x.strip_suffix(';')).map(String::from).unwrap_or(s);
        }
        Some(if r.oper > 0 { s.replace('$', ".") } else { s })
    }

    fn clase(&self, i: u64) -> String {
        let s = self.texto(i).unwrap_or_else(|| "?".into());
        limpio(s.rsplit('/').next().unwrap_or(&s).trim_start_matches('.'))
    }

    fn nombre(&self, m: &Msj, k: u32) -> Option<String> {
        self.texto(m.n(k)?)
    }

    /// Tipo en línea o por su índice en la tabla.
    fn tipo_de(&self, m: &Msj, k: u32, id: u32, prof: u32) -> Option<String> {
        if let Some(t) = m.m(k) {
            return Some(self.tipo(&t, false, prof));
        }
        let i = m.n(id)?;
        Some(self.tipo(self.tipos.get(usize::try_from(i).ok()?)?, self.nulos.is_some_and(|n| i >= n), prof))
    }

    fn tipo(&self, t: &Msj, nulo: bool, prof: u32) -> String {
        if prof > MAX_PROF {
            return "…".into();
        }
        crate::pasos::sumar(10);
        let nulo = nulo || t.n(3).is_some_and(|v| v != 0);
        // Un tipo de Java sin anotar va de `T` a `T?`: se marca como en Kotlin, con `!`.
        let fin = if t.n(4).is_some() { "!" } else if nulo { "?" } else { "" };
        let base = if let Some(a) = t.n(12) {
            self.clase(a)
        } else if let Some(c) = t.n(6) {
            self.clase(c)
        } else if let Some(v) = t.n(7) {
            self.vars.get(&v).cloned().unwrap_or_else(|| "?".into())
        } else if let Some(v) = t.n(9) {
            self.clase(v)
        } else {
            "?".into()
        };
        let mut largo = 0;
        let args: Vec<String> = t
            .todos(2)
            .filter_map(Msj::leer)
            .map(|a| {
                if largo > MAX_TEXTO {
                    return "…".into();
                }
                let p = a.n(1).unwrap_or(2);
                let x = if p == 3 { None } else { self.tipo_de(&a, 2, 3, prof + 1) };
                let x = match x {
                    Some(x) => format!("{}{x}", ["in ", "out ", ""].get(p as usize).unwrap_or(&"")),
                    None => "*".into(),
                };
                largo += x.len();
                x
            })
            .collect();
        // Tipos de función.
        if let Some(n) = base.strip_prefix("Function").and_then(|n| n.parse::<usize>().ok()).filter(|n| n + 1 == args.len()) {
            let susp = t.n(1).is_some_and(|f| f & 1 != 0) && n >= 1;
            let sin = |s: &str| s.trim_start_matches("in ").trim_start_matches("out ").to_string();
            let (ps, r) = if susp {
                let r = sin(&args[n - 1]);
                (&args[..n - 1], r.strip_prefix("Continuation<").and_then(|r| r.strip_suffix('>')).map(sin).unwrap_or(r))
            } else {
                (&args[..n], sin(&args[n]))
            };
            let f = format!("{}({}) -> {r}", if susp { "suspend " } else { "" }, ps.iter().map(|p| sin(p)).collect::<Vec<_>>().join(", "));
            return if fin.is_empty() { f } else { format!("({f}){fin}") };
        }
        if args.is_empty() { format!("{base}{fin}") } else { format!("{base}<{}>{fin}", args.join(", ")) }
    }

    /// Declara los parámetros de tipo y los escribe.
    fn params_tipo(&mut self, m: &Msj, k: u32) -> String {
        let v: Vec<Msj> = m.todos(k).filter_map(Msj::leer).collect();
        for p in &v {
            if let (Some(i), Some(n)) = (p.n(1), self.nombre(p, 2)) {
                self.vars.insert(i, limpio(&n));
            }
        }
        if v.is_empty() {
            return String::new();
        }
        let v: Vec<String> = v
            .iter()
            .map(|p| {
                let var = ["in ", "out ", ""].get(p.n(4).unwrap_or(2) as usize).unwrap_or(&"");
                let lim = self.tipo_de(p, 5, 6, 0).filter(|t| t != "Any?").map(|t| format!(" : {t}")).unwrap_or_default();
                format!("{}{var}{}{lim}", if p.n(3).is_some_and(|x| x != 0) { "reified " } else { "" }, self.nombre(p, 2).map(|n| limpio(&n)).unwrap_or_default())
            })
            .collect();
        format!("<{}>", v.join(", "))
    }

    fn params(&self, m: &Msj, k: u32) -> (Vec<String>, String) {
        let mut nombres = vec![];
        let mut v = vec![];
        for p in m.todos(k).filter_map(Msj::leer) {
            let f = p.n(1).unwrap_or(0);
            let n = limpio(&self.nombre(&p, 2).unwrap_or_else(|| "?".into()));
            let var = self.tipo_de(&p, 4, 6, 0);
            let t = var.clone().or_else(|| self.tipo_de(&p, 3, 5, 0)).unwrap_or_else(|| "?".into());
            let mods = format!("{}{}{}", if var.is_some() { "vararg " } else { "" }, if f & 4 != 0 { "crossinline " } else { "" }, if f & 8 != 0 { "noinline " } else { "" });
            v.push(format!("{mods}{n}: {t}{}", if f & 2 != 0 { " = …" } else { "" }));
            nombres.push(n);
        }
        (nombres, v.join(", "))
    }
}

fn visib(f: u64) -> &'static str {
    ["internal ", "private ", "protected ", "", "private ", ""].get((f >> 1 & 7) as usize).unwrap_or(&"")
}
fn modal(f: u64) -> &'static str {
    ["", "open ", "abstract ", "sealed "][(f >> 4 & 3) as usize]
}

/// Añade a la clase lo que dicen sus metadatos. `None` si no se entienden.
pub fn aplicar(c: &mut Clase) -> Option<()> {
    let a = c.anots.iter().find(|a| a.tipo.es_clase("kotlin/Metadata"))?;
    let campo = |n: &str| a.valores.iter().find(|v| &*v.0 == n).map(|v| &v.1);
    let cadenas = |n: &str| -> Vec<Vec<u16>> {
        let uno = |v: &ValorAnot| if let ValorAnot::Lit(Lit::Cadena(s), _) = v { Some(s.to_vec()) } else { None };
        match campo(n) {
            Some(ValorAnot::Lista(v)) => v.iter().filter_map(uno).collect(),
            Some(v) => uno(v).into_iter().collect(),
            None => vec![],
        }
    };
    let k = if let Some(ValorAnot::Lit(Lit::Int(k), _)) = campo("k") { *k } else { 1 };
    // 1 clase, 2 archivo, 5 parte de una fachada; el resto (3 lambda, 4 fachada) no declara nada.
    if !matches!(k, 1 | 2 | 5) {
        return Some(());
    }
    let d2: Vec<String> = cadenas("d2").iter().map(|s| String::from_utf16_lossy(s)).collect();
    let datos = bytes(&cadenas("d1"));
    let mut p = 0;
    let l = usize::try_from(varint(&datos, &mut p)?).ok()?;
    let tabla = Msj::leer(datos.get(p..p.checked_add(l)?)?)?;
    let m = Msj::leer(&datos[p + l..])?;
    let mut regs: Vec<Registro> = vec![];
    for r in tabla.todos(1).filter_map(Msj::leer) {
        let n = r.n(1).unwrap_or(1) as usize;
        if n > d2.len().saturating_sub(regs.len()) + 100_000 || regs.len() > 200_000 {
            return None;
        }
        let x = Registro {
            fija: r.n(2).map(|x| x as usize),
            oper: r.n(3).unwrap_or(0),
            trozo: r.ns(4),
            cambio: r.ns(5),
            texto: r.todos(6).next().map(|b| String::from_utf8_lossy(b).into_owned()),
        };
        regs.extend(std::iter::repeat_n(x, n));
    }
    let tt = m.m(30);
    let tipos: Vec<Msj> = tt.iter().flat_map(|t| t.todos(1)).map(|b| Msj::leer(b).unwrap_or(Msj(vec![]))).collect();
    let mut lee = Lee { d2: &d2, regs, tipos, nulos: tt.as_ref().and_then(|t| t.n(2)), vars: HashMap::new() };
    let es_clase = k == 1;
    let gen_clase = if es_clase { lee.params_tipo(&m, 5) } else { String::new() };

    // Firma JVM: nombre y, si no se deduce de los tipos, descriptor.
    let firma = |lee: &Lee, s: Option<Msj>, defecto: Option<&str>| -> Option<(String, Option<String>)> {
        let n = s.as_ref().and_then(|s| lee.nombre(s, 1)).or_else(|| defecto.map(String::from))?;
        Some((n, s.as_ref().and_then(|s| lee.nombre(s, 2))))
    };
    let metodo = |c: &Clase, f: &(String, Option<String>), n: usize| -> Option<usize> {
        let mut v = c.metodos.iter().enumerate().filter(|(_, m)| *m.nombre == *f.0 && match &f.1 {
            Some(d) => *m.desc == **d,
            None => m.tipo.args.len() == n && !m.es(acc::SYNTHETIC),
        });
        let r = v.next()?.0;
        if v.next().is_some() { None } else { Some(r) }
    };

    // Propiedades.
    for x in m.todos(if es_clase { 10 } else { 4 }).filter_map(Msj::leer) {
        let Some(n) = lee.nombre(&x, 2) else { continue };
        let f = x.n(11).unwrap_or(518);
        let antes = lee.vars.clone();
        let gene = lee.params_tipo(&x, 4);
        let rec = lee.tipo_de(&x, 5, 10, 0);
        let t = lee.tipo_de(&x, 3, 9, 0).unwrap_or_else(|| "?".into());
        lee.vars = antes;
        let var = f >> 8 & 1 != 0;
        let gene = if gene.is_empty() { gene } else { format!("{gene} ") };
        let s = format!(
            "{}{}{}{}{} {gene}{}{}: {t}{}",
            visib(f),
            modal(f),
            if f >> 11 & 1 != 0 { "const " } else { "" },
            if f >> 12 & 1 != 0 { "lateinit " } else { "" },
            if var { "var" } else { "val" },
            rec.as_ref().map(|r| format!("{r}.")).unwrap_or_default(),
            limpio(&n),
            if f >> 15 & 1 != 0 { " by …" } else { "" }
        );
        let jvm = x.m(100);
        let campo = jvm.as_ref().and_then(|j| j.m(1)).and_then(|j| firma(&lee, Some(j), Some(&n)));
        let get = jvm.as_ref().and_then(|j| j.m(3)).and_then(|j| firma(&lee, Some(j), None));
        let set = jvm.as_ref().and_then(|j| j.m(4)).and_then(|j| firma(&lee, Some(j), None));
        let nr = rec.is_some() as usize;
        let en_campo = campo.and_then(|k| c.campos.iter().position(|f| *f.nombre == *k.0));
        let en_get = get.and_then(|g| metodo(c, &g, nr));
        if let Some(i) = en_campo {
            c.campos[i].kotlin = Some(s.as_str().into());
        } else if let Some(i) = en_get {
            c.metodos[i].kotlin = Some(s.as_str().into());
        }
        if let Some(i) = set.and_then(|g| metodo(c, &g, nr + 1)) {
            let valor = x.m(6).and_then(|p| lee.nombre(&p, 2)).filter(|n| !n.starts_with('<')).unwrap_or_else(|| "value".into());
            nombrar(&mut c.metodos[i], rec.iter().map(|_| "receptor".to_string()).chain([valor]).collect());
        }
    }

    // Funciones.
    for x in m.todos(if es_clase { 9 } else { 3 }).filter_map(Msj::leer) {
        let Some(n) = lee.nombre(&x, 2) else { continue };
        let f = x.n(9).unwrap_or(6);
        let antes = lee.vars.clone();
        let gene = lee.params_tipo(&x, 4);
        let rec = lee.tipo_de(&x, 5, 8, 0);
        let (nombres, ps) = lee.params(&x, 6);
        let t = lee.tipo_de(&x, 3, 7, 0).unwrap_or_else(|| "?".into());
        lee.vars = antes;
        let susp = f >> 13 & 1 != 0;
        let mods: String = [(13, "suspend "), (11, "tailrec "), (10, "inline "), (9, "infix "), (8, "operator ")].iter().filter(|m| f >> m.0 & 1 != 0).map(|m| m.1).collect();
        let gene = if gene.is_empty() { gene } else { format!("{gene} ") };
        let s = format!("{}{}{mods}fun {gene}{}{}({ps}){}", visib(f), modal(f), rec.as_ref().map(|r| format!("{r}.")).unwrap_or_default(), limpio(&n), if t == "Unit" { String::new() } else { format!(": {t}") });
        let todos: Vec<String> = rec.iter().map(|_| "receptor".to_string()).chain(nombres).chain(susp.then(|| "continuation".to_string())).collect();
        let Some(j) = firma(&lee, x.m(100), Some(&n)) else { continue };
        if let Some(i) = metodo(c, &j, todos.len()) {
            c.metodos[i].kotlin = Some(s.as_str().into());
            nombrar(&mut c.metodos[i], todos);
        }
    }
    if !es_clase {
        return Some(());
    }

    // Constructores y la propia clase.
    let mut principal = String::new();
    for x in m.todos(8).filter_map(Msj::leer) {
        let f = x.n(1).unwrap_or(6);
        let segundo = f >> 4 & 1 != 0;
        let (nombres, ps) = lee.params(&x, 2);
        if !segundo {
            let v = visib(f);
            principal = if v.is_empty() { format!("({ps})") } else { format!(" {v}constructor({ps})") };
        }
        let Some(j) = firma(&lee, x.m(100), Some("<init>")) else { continue };
        if let Some(i) = metodo(c, &j, nombres.len()) {
            if segundo {
                c.metodos[i].kotlin = Some(format!("{}constructor({ps})", visib(f)).into());
            }
            nombrar(&mut c.metodos[i], nombres);
        }
    }
    let f = m.n(1).unwrap_or(6);
    let clase = ["class", "interface", "enum class", "enum entry", "annotation class", "object", "companion object"].get((f >> 6 & 7) as usize).unwrap_or(&"class");
    let mods: String = [(9, "inner "), (10, "data "), (13, "value "), (14, "fun ")].iter().filter(|m| f >> m.0 & 1 != 0).map(|m| m.1).collect();
    let modal = if matches!(f >> 6 & 7, 1 | 4) && f >> 4 & 3 == 2 { "" } else { modal(f) };
    let mut sup: Vec<String> = m.todos(6).filter_map(Msj::leer).map(|t| lee.tipo(&t, false, 0)).collect();
    sup.extend(m.ns(2).iter().filter_map(|i| lee.tipos.get(*i as usize)).map(|t| lee.tipo(t, false, 0)));
    sup.retain(|s| s != "Any");
    let n = m.n(3).map(|i| lee.clase(i)).unwrap_or_default();
    let n = n.rsplit('.').next().unwrap_or("").to_string();
    let objeto = matches!(f >> 6 & 7, 5 | 6);
    let s = format!("{}{modal}{mods}{clase} {n}{gen_clase}{}{}", visib(f), if objeto || principal == "()" { "" } else { &principal }, if sup.is_empty() { String::new() } else { format!(" : {}", sup.join(", ")) });
    c.kotlin_decl = Some(s.into());
    Some(())
}

fn nombrar(m: &mut Metodo, v: Vec<String>) {
    if m.nombres_param.is_empty() && m.tipo.args.len() == v.len() {
        m.nombres_param = v.into_iter().map(|n| (Some(Nom::from(n)), 0)).collect();
    }
}
