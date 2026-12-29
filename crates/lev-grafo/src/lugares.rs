//! Dónde queda escrita cada cosa en el código de llaves (Java, C#) que entrega un motor.
use crate::{Obra, NADA};
use rustc_hash::FxHashMap;

/// Declaración vista en un texto.
#[derive(Clone, Debug, PartialEq)]
pub struct Lugar {
    /// Clases que la rodean: `Exterior.Interior`.
    pub clase: String,
    pub nombre: String,
    /// Número de parámetros; `NADA` si no es una función.
    pub params: u32,
    pub linea: u32,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum T<'a> {
    Id(&'a str),
    P(u8),
}
/// Nombres y signos, sin comentarios, cadenas ni números.
fn trozos(t: &str) -> Vec<(T<'_>, u32)> {
    let b = t.as_bytes();
    let (mut v, mut i, mut l) = (vec![], 0, 1u32);
    let hasta = |i: usize, fin: &[u8]| b[i..].windows(fin.len()).position(|w| w == fin).map_or(b.len(), |k| i + k + fin.len());
    while i < b.len() {
        let c = b[i];
        let ini = i;
        match c {
            b'/' if b.get(i + 1) == Some(&b'/') => i = memo(b, i),
            b'/' if b.get(i + 1) == Some(&b'*') => i = hasta(i + 2, b"*/"),
            b'#' if v.last().is_none_or(|x: &(T, u32)| x.1 != l) => i = memo(b, i),
            b'"' if b[i..].starts_with(b"\"\"\"") => i = hasta(i + 3, b"\"\"\""),
            b'"' | b'\'' => {
                let literal = c == b'"' && ini > 0 && (b[ini - 1] == b'@' || b[ini - 1] == b'$' && ini > 1 && b[ini - 2] == b'@');
                i += 1;
                while i < b.len() {
                    if b[i] == b'\\' && !literal { i += 2; continue }
                    if b[i] == c { if literal && b.get(i + 1) == Some(&c) { i += 2; continue } break }
                    i += 1;
                }
                i += 1;
            }
            c if c.is_ascii_alphabetic() || c == b'_' || c == b'$' || c >= 0x80 => {
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'$' || b[i] >= 0x80) { i += 1 }
                v.push((T::Id(t.get(ini..i).unwrap_or("")), l));
            }
            c if c.is_ascii_digit() => while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') { i += 1 },
            c => {
                if !c.is_ascii_whitespace() { v.push((T::P(c), l)) }
                i += 1;
            }
        }
        i = i.min(b.len());
        l += b[ini..i].iter().filter(|c| **c == b'\n').count() as u32;
    }
    v
}
fn memo(b: &[u8], i: usize) -> usize {
    b[i..].iter().position(|c| *c == b'\n').map_or(b.len(), |k| i + k)
}

/// Clases, métodos y campos que declara un texto, en orden.
pub fn declaraciones(t: &str) -> Vec<Lugar> {
    let v = trozos(t);
    let mira = |k: usize| v.get(k).map(|x| x.0);
    let salta = |mut k: usize, abre: u8, cierra: u8| {
        let (mut n, fin) = (0, k + 300);
        while let Some(x) = mira(k) {
            // Un «<» suelto no abre nada: no se busca lejos su pareja.
            if abre == b'<' && k > fin { return k }
            if x == T::P(abre) { n += 1 } else if x == T::P(cierra) { n -= 1; if n == 0 { return k } }
            k += 1;
        }
        k
    };
    let mut r: Vec<Lugar> = vec![];
    // Con cada llave abierta: la ruta de la clase, si lo es, y si aún van las constantes de una enumeración.
    let mut pila: Vec<Option<(String, bool)>> = vec![];
    let mut viene: Option<(String, bool)> = None;
    let mut k = 0;
    while let Some(x) = mira(k) {
        let l = v[k].1;
        let en_clase = match pila.last() { None => Some((String::new(), false)), Some(c) => c.clone() };
        match x {
            T::P(b'{') => { pila.push(viene.take().filter(|_| pila.len() < 60)); }
            T::P(b'}') => { pila.pop(); }
            T::P(b';') => { viene = None; if let Some(Some(c)) = pila.last_mut() { c.1 = false } }
            T::P(b'[') if en_clase.is_some() => k = salta(k, b'[', b']'),
            T::P(b'@') if matches!(mira(k + 1), Some(T::Id(n)) if n != "interface") => {
                k += 1;
                while mira(k + 1) == Some(T::P(b'.')) { k += 2 }
                if mira(k + 1) == Some(T::P(b'(')) { k = salta(k + 1, b'(', b')') }
            }
            // El valor inicial de un campo.
            T::P(b'=') if en_clase.is_some() && mira(k + 1) != Some(T::P(b'>')) => {
                let mut n = 0;
                while let Some(x) = mira(k) {
                    match x { T::P(b'{' | b'(' | b'[') => n += 1, T::P(b'}' | b')' | b']') => { n -= 1; if n < 0 { k -= 1; break } } T::P(b';') if n == 0 => { k -= 1; break } T::P(b',') if n == 0 && en_clase.as_ref().is_some_and(|c| c.1) => { k -= 1; break } _ => {} }
                    k += 1;
                }
            }
            T::Id("namespace") if en_clase.is_some() && viene.is_none() => viene = en_clase,
            T::Id("class" | "interface" | "enum" | "record" | "struct") if en_clase.is_some() && viene.is_none() => {
                // `record struct X`, `enum class X`.
                let mut q = k + 1;
                while matches!(mira(q), Some(T::Id("class" | "struct"))) { q += 1 }
                if let Some(T::Id(n)) = mira(q) && !(x == T::Id("record") && !matches!(mira(q + 1), Some(T::P(b'(' | b'<' | b'{' | b':' | b';')) | Some(T::Id("implements" | "where")))) {
                    let fuera = en_clase.map(|c| c.0).unwrap_or_default();
                    r.push(Lugar { clase: fuera.clone(), nombre: n.into(), params: NADA, linea: v[q].1 });
                    viene = Some((if fuera.is_empty() { n.into() } else { format!("{fuera}.{n}") }, x == T::Id("enum")));
                    k = q;
                }
            }
            T::Id(n) if viene.is_none() && !pila.is_empty() && let Some((clase, constantes)) = en_clase => {
                let mut q = k + 1;
                // Los parámetros de tipo de C# van detrás del nombre.
                if mira(q) == Some(T::P(b'<')) && !constantes { let f = salta(q, b'<', b'>'); if mira(f + 1) == Some(T::P(b'(')) { q = f + 1 } }
                match mira(q) {
                    _ if constantes => {
                        r.push(Lugar { clase, nombre: n.into(), params: NADA, linea: l });
                        if mira(k + 1) == Some(T::P(b'(')) { k = salta(k + 1, b'(', b')') }
                    }
                    Some(T::P(b'(')) => {
                        let fin = salta(q, b'(', b')');
                        let (mut n1, mut hay, mut comas) = (0i32, false, 0);
                        for x in &v[(q + 1).min(v.len())..fin.min(v.len())] {
                            hay = true;
                            match x.0 { T::P(b'(' | b'<' | b'[' | b'{') => n1 += 1, T::P(b')' | b'>' | b']' | b'}') => n1 -= 1, T::P(b',') if n1 == 0 => comas += 1, _ => {} }
                        }
                        if matches!(mira(fin + 1), Some(T::P(b'{' | b';' | b'=' | b':')) | Some(T::Id("throws" | "where" | "default"))) {
                            r.push(Lugar { clase, nombre: n.into(), params: if hay { comas + 1 } else { 0 }, linea: l });
                        }
                        // Lo que queda de la cabecera, o el cuerpo de una expresión.
                        k = fin;
                        let mut expresion = false;
                        while let Some(x) = mira(k + 1) {
                            match x {
                                T::P(b';' | b'}') => break,
                                T::P(b'{') if !expresion => break,
                                T::P(b'{') => k = salta(k + 1, b'{', b'}'),
                                T::P(b'(') => k = salta(k + 1, b'(', b')'),
                                T::P(b'=') => { expresion = true; k += 1 }
                                _ => k += 1,
                            }
                        }
                    }
                    Some(T::P(b';' | b'=' | b',' | b'{')) if k > 0 && matches!(v[k - 1].0, T::Id(_) | T::P(b'>' | b']' | b'?' | b'*' | b',')) => r.push(Lugar { clase, nombre: n.into(), params: NADA, linea: l }),
                    _ => {}
                }
            }
            _ => {}
        }
        k += 1;
    }
    r
}

/// Lo que se busca en un texto.
pub struct Buscado {
    pub clase: String,
    pub nombre: String,
    pub params: u32,
    pub nodo: u32,
}
impl Obra {
    /// Pone a cada nodo su línea. Donde el texto no permite distinguir, solo el archivo.
    pub fn situar_en(&mut self, archivo: u32, lugares: &[Lugar], v: &[Buscado]) {
        let mut de: FxHashMap<(&str, &str), Vec<&Lugar>> = FxHashMap::default();
        for l in lugares { de.entry((&l.clase, &l.nombre)).or_default().push(l) }
        let mut quieren: FxHashMap<(&str, &str), Vec<&Buscado>> = FxHashMap::default();
        for b in v { quieren.entry((&b.clase, &b.nombre)).or_default().push(b) }
        for (c, bs) in quieren {
            let hay = de.get(&c).map_or(&[][..], |v| v);
            for b in &bs {
                let iguales = |x: u32| (x == NADA) == (b.params == NADA) && (b.params == NADA || x == b.params);
                // Con el mismo número de parámetros van en el orden en que se declararon, si no falta ninguno.
                let mios: Vec<&&Lugar> = hay.iter().filter(|l| iguales(l.params)).collect();
                let otros: Vec<&&Buscado> = bs.iter().filter(|o| iguales(o.params)).collect();
                let l = if mios.len() == otros.len() { otros.iter().position(|o| o.nodo == b.nodo).map(|k| mios[k].linea) }
                    // Los dos accesores de una propiedad se escriben juntos.
                    else if mios.len() == 1 && b.params == NADA { Some(mios[0].linea) }
                    else if hay.len() == 1 && bs.len() == 1 { Some(hay[0].linea) } else { None };
                self.situar(b.nodo, archivo, l.unwrap_or(0));
            }
        }
    }
}

#[cfg(test)]
mod pruebas {
    use super::*;
    fn de(t: &str) -> Vec<(String, u32, u32)> {
        declaraciones(t).into_iter().map(|l| (if l.clase.is_empty() { l.nombre } else { format!("{}.{}", l.clase, l.nombre) }, l.params, l.linea)).collect()
    }
    fn esp(v: &[(&str, u32, u32)]) -> Vec<(String, u32, u32)> {
        v.iter().map(|x| (x.0.into(), x.1, x.2)).collect()
    }
    #[test]
    fn java() {
        let t = "package a;\n@Marca(x = \"{\")\npublic final class A<T> extends B implements C {\n  private static final Map<String, List<Integer>> m = new HashMap<>() {{ put(1, 2); }};\n  int x, y;\n  /* void no() { } */ A(int a, Map<K, V> b) throws E {\n    f(1); if (x) { g(); }\n  }\n  @Override\n  abstract <R> R uno();\n  enum Color { ROJO(1), VERDE { void h() {} }; final int v; Color(int v) { this.v = v; } }\n  record P(int a, int b) {}\n}\n";
        assert_eq!(de(t), esp(&[("A", NADA, 3), ("A.m", NADA, 4), ("A.x", NADA, 5), ("A.y", NADA, 5), ("A.A", 2, 6), ("A.uno", 0, 10), ("A.Color", NADA, 11), ("A.Color.ROJO", NADA, 11), ("A.Color.VERDE", NADA, 11), ("A.Color.v", NADA, 11), ("A.Color.Color", 1, 11), ("A.P", NADA, 12)]));
    }
    #[test]
    fn csharp() {
        let t = "#nullable enable\nusing System;\nnamespace N;\n[Attr(1)]\npublic class A : B<int> {\n  [DllImport(\"x\")] static extern int Beep(uint a, uint b);\n  public int P { get; set; } = 3;\n  string s = @\"a\"\"{\";\n  int F<T>(T a) where T : class => a switch { _ => 1 };\n  public A(int x) : base(x) { }\n  void G() { int k = 0; H(k); }\n}\nenum E {\n  X = 1,\n  Y = (2),\n}\n";
        assert_eq!(de(t), esp(&[("A", NADA, 5), ("A.Beep", 2, 6), ("A.P", NADA, 7), ("A.s", NADA, 8), ("A.F", 1, 9), ("A.A", 1, 10), ("A.G", 0, 11), ("E", NADA, 13), ("E.X", NADA, 14), ("E.Y", NADA, 15)]));
    }
    #[test]
    fn texto_roto() {
        for t in ["class", "class A", "class A {", "}}}", "class A { int f(", "enum E { A(", "class A { x = ", "\"", "'", "@", "/*", "record", "class A { int f() =>", "\u{e9}\u{301} {", "class A { <<<<"] { declaraciones(t); }
        let hondo = "class A { ".repeat(20_000);
        declaraciones(&hondo[..20_000]);
    }
}
