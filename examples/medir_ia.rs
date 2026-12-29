//! Mide las propuestas de la IA con programas cuyos nombres reales se conocen.
//!
//! `medir_ia <leviathan-ia> <llama-server> <modelo.gguf> <ingles|espanol> <tope> <carpeta> programa...`: junto a cada `programa`, sin
//! símbolos, tiene que estar `programa.sim`, el mismo con ellos (`gcc -g`). Escribe una línea por nombre propuesto, con el
//! real y, si lo desmiente el código, por qué; y al final las cuentas.
//!
//! `FUNCIONES=<archivo>`: solo las que diga, con «programa<tab>función» en cada línea. `RAZONA=low,1024`: cuánto razona.
//! `REJUZGA=<lo que escribió antes>`: vuelve a comprobar esos nombres sin preguntar a ningún modelo.
//!
//! La verdad sale de DWARF: el nombre de la función; el de cada parámetro, por su orden (si ninguno es de coma flotante ni
//! va por partes); el de cada campo, por el tipo al que apunta ese parámetro y su desplazamiento. De las variables no se
//! sabe cuál es cuál después de optimizar: vale el de cualquiera de la función, que es más benévolo.
use anyhow::{Context, Result};
use gimli::{AttributeValue as V, DwAt, UnitOffset};
use leviathan::ia::{self, contraste::Hechos, proceso::{Ajustes, Con}, Suceso};
use leviathan::{gui::datos::Vista, persistencia, verificar::Opciones};
use object::{Object, ObjectSection};
use std::collections::{BTreeMap, BTreeSet, HashMap};

type R<'a> = gimli::EndianSlice<'a, gimli::LittleEndian>;
type Campos = BTreeMap<u64, String>;
#[derive(Default, Debug)]
struct Real { nombre: String, params: Option<Vec<(String, Campos)>>, devuelve: Campos, todas: BTreeSet<String> }

struct Lector<'a> { d: gimli::Dwarf<R<'a>>, u: gimli::Unit<R<'a>> }
impl<'a> Lector<'a> {
    fn attr(&self, o: UnitOffset, a: DwAt) -> Option<V<R<'a>>> {
        let e = self.u.entry(o).ok()?;
        if let Some(v) = e.attr_value(a) { return Some(v) }
        // Lo de una función o variable puede estar en su declaración o en su original.
        [gimli::DW_AT_abstract_origin, gimli::DW_AT_specification].iter().find_map(|r| match e.attr_value(*r)? { V::UnitRef(x) if x != o => self.attr(x, a), _ => None })
    }
    fn nombre(&self, o: UnitOffset) -> Option<String> {
        self.d.attr_string(&self.u, self.attr(o, gimli::DW_AT_name)?).ok()?.to_string_lossy().into_owned().into()
    }
    fn tipo(&self, o: UnitOffset) -> Option<UnitOffset> { match self.attr(o, gimli::DW_AT_type)? { V::UnitRef(x) => Some(x), _ => None } }
    /// Sin alias ni calificadores.
    fn llano(&self, mut o: UnitOffset) -> Option<(gimli::DwTag, UnitOffset)> {
        for _ in 0..20 {
            let t = self.u.entry(o).ok()?.tag();
            if !matches!(t, gimli::DW_TAG_typedef | gimli::DW_TAG_const_type | gimli::DW_TAG_volatile_type | gimli::DW_TAG_restrict_type) { return Some((t, o)) }
            o = self.tipo(o)?;
        }
        None
    }
    fn hijos(&self, o: UnitOffset) -> Vec<(gimli::DwTag, UnitOffset)> {
        let mut v = vec![];
        let Ok(mut t) = self.u.entries_tree(Some(o)) else { return v };
        let Ok(r) = t.root() else { return v };
        let mut h = r.children();
        while let Ok(Some(n)) = h.next() { v.push((n.entry().tag(), n.entry().offset())) }
        v
    }
    fn campos(&self, o: UnitOffset, base: u64, hondo: u8, r: &mut Campos) {
        for (t, m) in self.hijos(o).into_iter().filter(|x| x.0 == gimli::DW_TAG_member) {
            let _ = t;
            let d = base + self.attr(m, gimli::DW_AT_data_member_location).and_then(|v| v.udata_value()).unwrap_or(0);
            if let Some(n) = self.nombre(m) { r.entry(d).or_insert(n); }
            if let Some((gimli::DW_TAG_structure_type, s)) = self.tipo(m).and_then(|t| self.llano(t)) && hondo > 0 { self.campos(s, d, hondo - 1, r) }
        }
    }
    fn apunta(&self, t: Option<UnitOffset>) -> Campos {
        let mut r = Campos::new();
        if let Some((gimli::DW_TAG_pointer_type, p)) = t.and_then(|t| self.llano(t)) && let Some((gimli::DW_TAG_structure_type, s)) = self.tipo(p).and_then(|t| self.llano(t)) { self.campos(s, 0, 4, &mut r) }
        r
    }
    fn variables(&self, o: UnitOffset, r: &mut BTreeSet<String>) {
        for (t, h) in self.hijos(o) {
            if matches!(t, gimli::DW_TAG_variable | gimli::DW_TAG_formal_parameter) { r.extend(self.nombre(h)) }
            if matches!(t, gimli::DW_TAG_lexical_block | gimli::DW_TAG_inlined_subroutine) { self.variables(h, r) }
        }
    }
}

fn reales(b: &[u8]) -> Result<HashMap<u64, Real>> {
    let o = object::File::parse(b)?;
    let carga = |id: gimli::SectionId| -> Result<R> { Ok(R::new(o.section_by_name(id.name()).map_or(&[][..], |s| s.data().unwrap_or(&[])), gimli::LittleEndian)) };
    let d = gimli::Dwarf::load(carga)?;
    let mut r = HashMap::new();
    let mut us = d.units();
    let mut cabeceras = vec![];
    while let Some(h) = us.next()? { cabeceras.push(h) }
    for h in cabeceras {
        let l = Lector { d: gimli::Dwarf::load(carga)?, u: d.unit(h)? };
        let mut c = l.u.entries();
        let mut fs = vec![];
        while let Some(e) = c.next_dfs()? { if e.tag() == gimli::DW_TAG_subprogram { fs.push(e.offset()) } }
        for f in fs {
            let Some(dir) = l.u.entry(f)?.attr_value(gimli::DW_AT_low_pc).and_then(|v| l.d.attr_address(&l.u, v).ok().flatten()).filter(|d| *d != 0) else { continue };
            let mut x = Real { nombre: l.nombre(f).unwrap_or_default(), devuelve: l.apunta(l.tipo(f)), ..Default::default() };
            l.variables(f, &mut x.todas);
            x.params = l.hijos(f).into_iter().filter(|h| h.0 == gimli::DW_TAG_formal_parameter).map(|(_, p)| {
                let t = l.tipo(p);
                match t.and_then(|t| l.llano(t))? {
                    (gimli::DW_TAG_structure_type | gimli::DW_TAG_union_type, _) => return None,
                    (gimli::DW_TAG_base_type, b) if matches!(l.attr(b, gimli::DW_AT_encoding), Some(V::Encoding(gimli::DW_ATE_float))) => return None,
                    _ => {}
                }
                Some((l.nombre(p)?, l.apunta(t)))
            }).collect();
            r.insert(dir, x);
        }
    }
    Ok(r)
}

/// Palabras de un nombre, sin abreviar y con una sola de cada grupo de sinónimos.
fn palabras(n: &str) -> BTreeSet<String> {
    const IGUALES: [&str; 46] = ["buffer buf buff", "length len size sz siz count cnt num n nb total number amount", "string str s text txt cadena texto", "pointer ptr p", "index idx i j k pos position offset off indice posicion", "source src input in from origen entrada", "destination dst dest output out to target destino salida", "message msg", "context ctx state st estado",
        "current cur curr actual", "previous prev old anterior", "next nxt sig siguiente", "value val v valor", "element elem item node entry el nodo elemento", "character char ch c caracter", "file fp fd f stream strm archivo", "error err", "result res ret r resultado", "array arr list tabla table arreglo lista", "initialize init", "function func fn",
        "find search lookup buscar locate", "create new make alloc allocate crear nuevo nueva reservar", "delete free remove destroy release borrar liberar quitar", "print show display dump imprimir mostrar ver", "read load get fetch leer obtener", "write save put store set escribir guardar poner", "compare cmp equal comparar", "insert add append push insertar agregar anadir meter", "calculate compute calc calcular", "duplicate dup copy clone cpy copiar", "begin start first inicio", "end last finish fin", "left izq izquierda", "right der derecha",
        "argument arg args argc", "arguments argv", "parse analizar", "convert to conv convertir", "hash checksum crc sum suma", "row fila", "column col columna", "matrix mat matriz", "key clave", "parent padre", "code codigo"];
    let mut v = vec![String::new()];
    let mut antes = '_';
    for c in n.chars() {
        if !c.is_ascii_alphabetic() || c.is_ascii_uppercase() && antes.is_ascii_lowercase() { v.push(String::new()) }
        if c.is_ascii_alphabetic() { if let Some(u) = v.last_mut() { u.push(c.to_ascii_lowercase()) } }
        antes = c;
    }
    v.retain(|w| !w.is_empty() && !["the", "of", "a", "de", "la", "el", "and", "by", "por", "t", "for"].contains(&&w[..]));
    v.into_iter().map(|w| IGUALES.iter().find(|g| g.split(' ').any(|x| x == w)).map_or(w, |g| g.split(' ').next().unwrap_or("").to_string())).collect()
}
/// Una es la otra abreviada o conjugada: `mult` y `multiplicar`, `resta` y `restar`.
fn misma(a: &str, b: &str) -> bool {
    let comun = a.bytes().zip(b.bytes()).take_while(|x| x.0 == x.1).count();
    a == b || comun >= 3 && (comun == a.len().min(b.len()) || comun >= 4 && comun + 2 >= a.len().max(b.len()))
}
#[derive(Clone, Copy, PartialEq, Debug)]
enum Juicio { Igual, Parecido, Distinto, Opaco }
fn juzgar(dicho: &str, reales: &[&str]) -> Juicio {
    let norma = |s: &str| s.to_lowercase().replace('_', "");
    if reales.iter().any(|r| norma(r) == norma(dicho)) { return Juicio::Igual }
    let a = palabras(dicho);
    let parecido = reales.iter().any(|r| { let b = palabras(r); let n = a.iter().filter(|x| b.iter().any(|y| misma(x, y))).count(); n > 0 && n * 2 >= a.len().min(b.len()) });
    if parecido { return Juicio::Parecido }
    // Del nombre real no se saca qué es: no se puede decir que engañe.
    if reales.iter().all(|r| r.trim_end_matches(|c: char| c.is_ascii_digit()).len() <= 2) { Juicio::Opaco } else { Juicio::Distinto }
}

fn main() -> Result<()> {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let [motor, servidor, modelo, idioma, tope, carpeta, programas @ ..] = &a[..] else { anyhow::bail!("uso: medir_ia <leviathan-ia> <llama-server> <modelo> <ingles|espanol> <tope> <carpeta> programa...") };
    let aj = Ajustes { motor: motor.into(), con: Con { servidor: Some(servidor.into()), modelo: Some(modelo.into()), ..Default::default() }, cpu: std::env::var_os("CPU").is_some() };
    let razona = std::env::var("RAZONA").ok().and_then(|t| t.split_once(',').and_then(|(a, b)| Some((a.to_string(), b.parse::<u32>().ok()?)))).unwrap_or(ia::Razona::Poco.nivel(false));
    let solo: Option<BTreeSet<String>> = std::env::var_os("FUNCIONES").map(std::fs::read_to_string).transpose()?.map(|t| t.lines().map(String::from).collect());
    let idioma = if idioma == "espanol" { ia::Idioma::Espanol } else { ia::Idioma::Ingles };
    let ini = std::time::Instant::now();
    let (mut proceso, mut todo, mut preguntadas) = (None, vec![], 0);
    // Cuánto había por nombrar, para saber de qué parte no se dice nada.
    let mut hay: BTreeMap<&str, usize> = BTreeMap::new();
    let antes = std::env::var_os("REJUZGA").map(std::fs::read_to_string).transpose()?;
    for r in programas {
        let nombre = std::path::Path::new(r).file_name().context("sin nombre")?.to_string_lossy().into_owned();
        let verdad = reales(&std::fs::read(format!("{r}.sim"))?)?;
        let x = persistencia::abrir(r.as_ref(), &std::path::Path::new(carpeta).join(&nombre), &Opciones { entradas: 20, demostrar: false, ..Default::default() }, false, &Default::default())?;
        for v in x.docs.into_iter().map(Vista::nueva) {
            let Some(p) = v.programa() else { continue };
            let cuales: Vec<usize> = (0..p.funciones.len()).filter(|i| verdad.get(&p.funciones[*i].dir).is_some_and(|r| solo.as_ref().is_none_or(|s| s.contains(&format!("{nombre}\t{}", r.nombre)))) && ia::sin_nombre(&v, &p.funciones[*i])).take(tope.parse()?).collect();
            let h = Hechos::de(&v, &cuales);
            let encargos: Vec<ia::Encargo> = ia::orden(p, &cuales).into_iter().filter_map(|i| ia::encargo(&v, &h, i, idioma, razona.clone())).collect();
            if let Some(t) = &antes {
                let de: HashMap<&str, &ia::Encargo> = encargos.iter().filter_map(|e| Some((&verdad.get(&e.dir)?.nombre[..], e))).collect();
                for l in t.lines() {
                    let x: Vec<&str> = l.split('\t').collect();
                    let [pr, f, cl, an, dicho, _, _, ..] = x[..] else { continue };
                    if pr != nombre || cl == "resumen" { continue }
                    let Some(e) = de.get(f) else { continue };
                    let Some(id) = e.nombres().find(|n| n.1 == an).map(|n| n.0.to_string()) else { eprintln!("no está {pr} {f} {an}"); continue };
                    println!("{}\t{}", x[..7].join("\t"), e.desmiente(&id, an, dicho).unwrap_or_default());
                }
                continue;
            }
            preguntadas += encargos.len();
            for e in &encargos {
                for (de, n) in e.nombres() { *hay.entry(clase(de, n)).or_default() += 1 }
            }
            ia::trabajar(&aj, &encargos, &mut proceso, &Default::default(), &mut |v| { eprintln!("lento: {}", v.porque); true }, &mut |s| match s {
                Suceso::Hecha { dir, de, .. } => {
                    let Some(f) = verdad.get(&dir) else { return };
                    for q in de.propuestas.iter().filter(|q| q.de != "r") {
                        let reales: Vec<&str> = match &q.de[..] {
                            "f" => vec![&f.nombre],
                            x if x.starts_with("t@") => campo(&verdad, x).into_iter().collect(),
                            x => match x.strip_prefix("v@param_").and_then(|k| k.parse::<usize>().ok()) {
                                Some(k) => f.params.as_ref().and_then(|p| p.get(k - 1)).map(|p| &p.0[..]).into_iter().collect(),
                                None => f.todas.iter().map(|s| &s[..]).collect(),
                            },
                        };
                        // Sin saber el real no se juzga. `main` no es un nombre que describa nada.
                        if reales.is_empty() || q.de == "f" && f.nombre == "main" { continue }
                        let j = juzgar(&q.texto, &reales);
                        println!("{nombre}\t{}\t{}\t{}\t{}\t{}\t{j:?}\t{}", f.nombre, clase(&q.de, &q.antes), q.antes, q.texto, reales.join("|"), q.contradice);
                        todo.push((clase(&q.de, &q.antes), q.contradice.is_empty(), j));
                    }
                    if let Some(r) = de.propuestas.iter().find(|q| q.de == "r") { println!("{nombre}\t{}\tresumen\t\t{}\t\t\t{}", f.nombre, r.texto, r.contradice) }
                }
                Suceso::Fallo { nombre, motivo } => eprintln!("{nombre}: {motivo}"),
                Suceso::Avance(_) => {}
                Suceso::Listo(l) => eprintln!("{} en {}", l.modelo, l.donde),
            }).map_err(|e| anyhow::anyhow!("{e:?}"))?;
        }
    }
    let t = ini.elapsed().as_secs_f32();
    eprintln!("{preguntadas} funciones en {t:.0} s ({:.2} s cada una)", t / preguntadas.max(1) as f32);
    if let Some(p) = &proceso { eprintln!("{} trozos leídos y {} escritos", p.cuenta.0, p.cuenta.1) }
    eprintln!("{:<10} {:<12} {:>6} | {:>7} {:>7} {:>9} {:>9} {:>7}", "clase", "", "hay", "propone", "iguales", "parecidos", "distintos", "opacos");
    for c in ["funcion", "parametro", "variable", "campo"] {
        for (t, solo) in [("todos", false), ("sin choques", true)] {
            let v: Vec<Juicio> = todo.iter().filter(|x| x.0 == c && (x.1 || !solo)).map(|x| x.2).collect();
            let n = |j| v.iter().filter(|x| **x == j).count();
            eprintln!("{c:<10} {t:<12} {:>6} | {:>7} {:>7} {:>9} {:>9} {:>7}", hay.get(c).unwrap_or(&0), v.len(), n(Juicio::Igual), n(Juicio::Parecido), n(Juicio::Distinto), n(Juicio::Opaco));
        }
    }
    Ok(())
}
fn clase(de: &str, antes: &str) -> &'static str {
    match de.as_bytes().first() { Some(b'f') => "funcion", Some(b't') => "campo", _ if antes.starts_with("param_") => "parametro", _ => "variable" }
}
/// El nombre real de `t@<función>:<parámetro>+<desplazamiento>`.
fn campo<'a>(v: &'a HashMap<u64, Real>, id: &str) -> Option<&'a str> {
    let (a, d) = id.strip_prefix("t@")?.split_once('+')?;
    let (f, p) = a.split_once(':')?;
    let f = v.get(&u64::from_str_radix(f, 16).ok()?)?;
    let c = if p == "r" { &f.devuelve } else { &f.params.as_ref()?.get(p.parse::<usize>().ok()?.checked_sub(1)?)?.1 };
    c.get(&u64::from_str_radix(d, 16).ok()?).map(|s| &s[..])
}
