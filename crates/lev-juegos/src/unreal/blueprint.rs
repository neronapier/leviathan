//! Clases y funciones de Blueprint guardadas en un paquete, escritas como pseudocódigo.
use super::flujo::{Grafo, seguidas};
use super::kismet::{Perfil, Que, Sentencia, ident, limpio, sentencias};
use super::paquete::{Exporta, Paquete};
use crate::util::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
struct Propiedad {
    nombre: String,
    tipo: String,
    marcas: u64,
}
const PARAMETRO: u64 = 0x80;
const SALIDA: u64 = 0x100;
const DEVUELTO: u64 = 0x400;
const CONSTANTE: u64 = 0x2;
const EDITABLE: u64 = 0x1;
const EN_RED: u64 = 0x20;

/// Lo que tienen en común clases, estructuras y funciones.
struct Estructura<'a> {
    propiedades: Vec<Propiedad>,
    hijas: Vec<i32>,
    codigo: &'a [u8],
    memoria: usize,
    /// Dónde sigue lo propio de cada clase.
    fin: usize,
}
struct Funcion {
    nombre: String,
    propiedades: Vec<Propiedad>,
    marcas: u32,
    codigo: Vec<Sentencia>,
}
/// Funciones encontradas y las que no se pudieron leer.
#[derive(Default)]
pub struct Recuento {
    pub total: usize,
    pub fallos: Vec<String>,
}

/// Diferencias entre versiones, que se prueban hasta que todo cuadra.
#[derive(Clone, Copy)]
struct Forma {
    /// Propiedades dentro de su dueño (4.25) y no como exportaciones aparte.
    campos: bool,
    /// Solo la primera hija, encadenada con las demás (hasta 4.17).
    una: bool,
    doble: bool,
    /// Cada propiedad lleva sus marcas de objeto; las últimas versiones 5 ya no.
    marcas: bool,
}
fn propiedad(p: &Paquete, l: &mut Lector, f: Forma, h: usize) -> Res<Option<Propiedad>> {
    if h > 6 {
        return Err("tipo demasiado anidado".into());
    }
    let clase = p.nombre_en(l)?;
    if clase == "None" {
        return Ok(None);
    }
    let nombre = p.nombre_en(l)?;
    if f.marcas {
        l.u32()?;
    }
    if !p.cocinado && l.u32()? != 0 {
        // Notas del editor.
        for _ in 0..l.cuenta(12)? {
            p.nombre_en(l)?;
            super::iostore::texto(l)?;
        }
    }
    let veces = l.i32()?;
    if !(1..=1 << 20).contains(&veces) {
        return Err("propiedad imposible".into());
    }
    l.i32()?;
    let marcas = l.u64()?;
    l.u16()?;
    p.nombre_en(l)?;
    l.u8()?;
    let refe = |l: &mut Lector| -> Res<String> { let i = l.i32()?; if p.vale(i) { Ok(limpio(p.nombre_de(i)).to_string()) } else { Err("referencia inexistente".into()) } };
    let dentro = |l: &mut Lector| -> Res<String> { propiedad(p, l, f, h + 1)?.map(|x| x.tipo).ok_or_else(|| "tipo ausente".into()) };
    let base = clase.strip_suffix("Property").ok_or("propiedad desconocida")?;
    let tipo = match base {
        "Bool" => { l.bytes(6)?; "bool".into() }
        "Int" => "int".into(),
        "Float" => "float".into(),
        "Double" => "double".into(),
        "Str" => "String".into(),
        "Byte" => { let e = refe(l)?; if e.is_empty() { "byte".into() } else { e } }
        "Enum" => { let e = refe(l)?; dentro(l)?; e }
        "Struct" => refe(l)?,
        "Object" | "ObjectPtr" => refe(l)?,
        "Class" | "ClassPtr" => { refe(l)?; format!("Class<{}>", refe(l)?) }
        "WeakObject" | "LazyObject" | "SoftObject" => format!("{}<{}>", base.trim_end_matches("Object"), refe(l)?),
        "SoftClass" => { refe(l)?; format!("SoftClass<{}>", refe(l)?) }
        "Interface" => format!("Interface<{}>", refe(l)?),
        "Delegate" | "MulticastDelegate" | "MulticastInlineDelegate" | "MulticastSparseDelegate" => format!("{base}<{}>", refe(l)?),
        "Array" => format!("Array<{}>", dentro(l)?),
        "Set" => format!("Set<{}>", dentro(l)?),
        "Optional" => format!("Optional<{}>", dentro(l)?),
        "Map" => { let k = dentro(l)?; format!("Map<{k}, {}>", dentro(l)?) }
        "FieldPath" => { p.nombre_en(l)?; "FieldPath".into() }
        "Name" | "Text" | "Int8" | "Int16" | "Int64" | "UInt16" | "UInt32" | "UInt64" | "LargeWorldCoordinatesReal" => base.into(),
        _ => return Err(format!("propiedad {clase} desconocida")),
    };
    Ok(Some(Propiedad { nombre: ident(&nombre), tipo: if veces > 1 { format!("{tipo}[{veces}]") } else { tipo }, marcas }))
}
/// Propiedad de antes de 4.25: es una exportación más.
fn vieja(p: &Paquete, i: i32, h: usize) -> Option<Propiedad> {
    let e = p.exporta.get(usize::try_from(i).ok()?.checked_sub(1)?)?;
    let base = p.nombre_de(e.clase).strip_suffix("Property")?.to_string();
    let b = p.datos(e);
    let fin = |k: usize| le32(b, b.len().checked_sub(4 * k)?).ok().map(|x| x as i32).filter(|i| p.vale(*i));
    let refe = |k: usize| fin(k).map_or("?".into(), |i| limpio(p.nombre_de(i)).to_string());
    let dentro = |k: usize| fin(k).filter(|_| h < 6).and_then(|i| vieja(p, i, h + 1)).map_or("?".into(), |x| x.tipo);
    let tipo = match &*base {
        "Bool" => "bool".into(),
        "Int" => "int".into(),
        "Float" => "float".into(),
        "Double" => "double".into(),
        "Str" => "String".into(),
        "Byte" | "Struct" | "Object" => match refe(1) { t if t.is_empty() => "byte".into(), t => t },
        "Enum" => refe(2),
        "Class" => format!("Class<{}>", refe(1)),
        "SoftClass" => format!("SoftClass<{}>", refe(1)),
        "WeakObject" | "LazyObject" | "SoftObject" | "Interface" | "Delegate" | "MulticastDelegate" => format!("{}<{}>", base.trim_end_matches("Object"), refe(1)),
        "Array" | "Set" => format!("{base}<{}>", dentro(1)),
        "Map" => format!("Map<{}, {}>", dentro(2), dentro(1)),
        _ => base.clone(),
    };
    // Cuántas veces se repite, y detrás sus marcas: siguen a la lista vacía de propiedades del propio objeto.
    let k = [12, 16].into_iter().find(|i| le32(b, *i).is_ok_and(|n| (1..4096).contains(&n)))?;
    let marcas = le32(b, k + 4).ok()? as u64;
    Some(Propiedad { nombre: ident(&e.nombre), tipo, marcas })
}
/// Lee la parte común desde `i`. Es estricta: solo acepta lo que cuadra del todo.
fn estructura<'a>(p: &'a Paquete, k: i32, e: &Exporta, b: &'a [u8], i: usize, f: Forma) -> Res<Estructura<'a>> {
    let mut l = Lector::nuevo(b, false);
    l.i = i;
    if l.i32()? != e.padre {
        return Err("no empieza aquí".into());
    }
    let mut hijas = vec![];
    if f.una {
        // Hasta 4.17 las hijas iban encadenadas: aquí solo está la primera.
        hijas.push(l.i32()?);
    } else {
        for _ in 0..l.cuenta(4)? {
            hijas.push(l.i32()?);
        }
    }
    if hijas.iter().any(|h| !p.vale(*h) || *h > 0 && p.exporta[*h as usize - 1].fuera != k) {
        return Err("hija ajena".into());
    }
    let mut propiedades = vec![];
    if f.campos {
        for _ in 0..l.cuenta(16)? {
            propiedades.push(propiedad(p, &mut l, f, 0)?.ok_or("propiedad ausente")?);
        }
    } else {
        propiedades.extend(hijas.iter().filter_map(|h| vieja(p, *h, 0)));
    }
    let (memoria, n) = (us(l.i32()?)?, us(l.i32()?)?);
    let codigo = l.bytes(n)?;
    if (memoria == 0) != (n == 0) {
        return Err("tamaño del código imposible".into());
    }
    Ok(Estructura { propiedades, hijas, codigo, memoria, fin: l.i })
}
fn formas(p: &Paquete) -> Vec<Forma> {
    let nueva = |doble, marcas| Forma { campos: true, una: false, doble, marcas };
    let vieja = |una| Forma { campos: false, una, doble: false, marcas: true };
    match p.version.ue5 {
        0 => vec![nueva(false, true), vieja(false), vieja(true)],
        ..1004 => vec![nueva(false, true), nueva(true, true)],
        ..1017 => vec![nueva(true, true), nueva(false, true)],
        _ => vec![nueva(true, true), nueva(true, false)],
    }
}
fn funcion(p: &Paquete, k: i32, e: &Exporta) -> Res<Funcion> {
    let b = p.datos(e);
    let mut fallo = String::from("no se reconoce la función");
    for x in formas(p) {
        for i in 0..b.len().min(64) {
            let Ok(s) = estructura(p, k, e, b, i, x) else { continue };
            // Detrás: marcas, el número de red si lo hay y el evento al que pertenece.
            let Ok(marcas) = le32(b, s.fin) else { continue };
            let resto = b.len() - s.fin - 4 - if marcas & 0x40 != 0 { 2 } else { 0 }.min(b.len() - s.fin - 4);
            if resto != 8 && resto != 0 {
                continue;
            }
            match sentencias(p, s.codigo, s.memoria, Perfil { ruta: x.campos, doble: x.doble }) {
                Ok(codigo) => return Ok(Funcion { nombre: e.nombre.clone(), propiedades: s.propiedades, marcas, codigo }),
                Err(e) => fallo = e,
            }
        }
    }
    Err(fallo)
}
/// Variables de una clase: su parte común no tiene un sitio fijo, pero se reconoce por su padre y sus hijas.
fn clase<'a>(p: &'a Paquete, k: i32, e: &Exporta) -> Option<Estructura<'a>> {
    let b = p.datos(e);
    let propias = p.exporta.iter().filter(|x| x.fuera == k && p.nombre_de(x.clase) == "Function").count();
    formas(p).into_iter().find_map(|x| {
        (0..b.len().saturating_sub(16)).find_map(|i| {
            if b[i..i + 4] != e.padre.to_le_bytes() {
                return None;
            }
            estructura(p, k, e, b, i, x).ok().filter(|s| x.una || s.hijas.iter().filter(|h| p.clase_de(**h) == "Function").count() == propias)
        })
    })
}
fn marcas_de(m: u32) -> String {
    [(0x400u32, "final"), (0x2000, "static"), (0x4000_0000, "const"), (0x1000_0000, "pure"), (0x40000, "private"), (0x80000, "protected"), (0x40, "net"), (0x200000, "server"), (0x100_0000, "client"), (0x4000, "multicast"), (0x80, "reliable")]
        .iter().filter(|x| m & x.0 != 0).map(|x| format!("{} ", x.1)).collect()
}
impl Funcion {
    fn cabecera(&self) -> String {
        let evento = self.marcas & 0x800 != 0;
        let mut v = vec![];
        let mut sale = String::new();
        for x in self.propiedades.iter().filter(|x| x.marcas & PARAMETRO != 0) {
            if x.marcas & DEVUELTO != 0 {
                sale = format!(" -> {}", x.tipo);
            } else {
                v.push(format!("{}{}: {}", if x.marcas & SALIDA != 0 && x.marcas & CONSTANTE == 0 { "out " } else { "" }, x.nombre, x.tipo));
            }
        }
        format!("{}{} {}({}){sale}", marcas_de(self.marcas), if evento { "event" } else { "function" }, ident(&self.nombre), v.join(", "))
    }
}
/// El pseudocódigo de cada clase de Blueprint del paquete, o nada si no tiene.
pub fn texto(p: &Paquete, r: &mut Recuento) -> Option<String> {
    let mut o = String::new();
    let es = |i: i32, n: &str| p.nombre_de(i) == n;
    for (i, e) in p.exporta.iter().enumerate() {
        let c = p.nombre_de(e.clase);
        // Las clases que genera el editor: BlueprintGeneratedClass, WidgetBlueprintGeneratedClass…
        if !c.ends_with("GeneratedClass") {
            continue;
        }
        let k = i as i32 + 1;
        let mut buenas: Vec<Funcion> = vec![];
        let mut malas: BTreeMap<String, String> = BTreeMap::new();
        for (j, f) in p.exporta.iter().enumerate().filter(|f| f.1.fuera == k && (es(f.1.clase, "Function") || es(f.1.clase, "DelegateFunction") || es(f.1.clase, "SparseDelegateFunction"))) {
            r.total += 1;
            match protegido(|| funcion(p, j as i32 + 1, f)) {
                Ok(f) => buenas.push(f),
                Err(x) => {
                    r.fallos.push(format!("{}.{}: {x}", e.nombre, f.nombre));
                    malas.insert(f.nombre.clone(), x);
                }
            }
        }
        o += &format!("// {}\nclass {} extends {} {{\n", p.nombre, limpio(&e.nombre), limpio(&p.ruta_de(e.padre)));
        match clase(p, k, e) {
            Some(s) => for x in s.propiedades.iter().filter(|x| x.nombre != "UberGraphFrame") {
                o += &format!("    {}{}var {}: {};\n", if x.marcas & EDITABLE != 0 { "edit " } else { "" }, if x.marcas & EN_RED != 0 { "replicated " } else { "" }, x.nombre, x.tipo);
            },
            None => o += "    // No se pudieron leer sus variables.\n",
        }
        cuerpos(&buenas, &mut o);
        for (n, x) in malas {
            o += &format!("\n    // La función {n} no se pudo leer: {x}\n");
        }
        o += "}\n\n";
    }
    if o.is_empty() { None } else { Some(o) }
}
fn cuerpos(v: &[Funcion], o: &mut String) {
    // El grafo de eventos es una sola función a la que cada evento entra por un sitio.
    let mut grafo = v.iter().find(|f| f.nombre.starts_with("ExecuteUbergraph")).map(|f| (f, Grafo::nuevo(&f.codigo)));
    for f in v.iter().filter(|f| !f.nombre.starts_with("ExecuteUbergraph")) {
        *o += &format!("\n    {}", f.cabecera());
        if f.codigo.iter().all(|s| matches!(s.que, Que::Nada | Que::Fin) || s.que == Que::Devuelve(String::new())) {
            *o += if f.nombre.ends_with("__DelegateSignature") { ";\n" } else { " {}\n" };
            continue;
        }
        *o += " {\n";
        for x in f.propiedades.iter().filter(|x| x.marcas & PARAMETRO == 0) {
            *o += &format!("        var {}: {};\n", x.nombre, x.tipo);
        }
        // Un evento solo copia sus parámetros y entra en el grafo: se escribe aquí mismo lo que hace.
        let entra = f.codigo.iter().position(|s| matches!(s.que, Que::Grafo(..))).filter(|i| {
            grafo.is_some() && f.codigo[..*i].iter().all(|s| matches!(s.que, Que::Hace(_) | Que::Nada)) && f.codigo[*i + 1..].iter().all(|s| matches!(s.que, Que::Nada | Que::Fin) || s.que == Que::Devuelve(String::new()))
        });
        let (antes, sitio) = match entra { Some(i) => (&f.codigo[..i], match f.codigo[i].que { Que::Grafo(n, _) => Some(n), _ => None }), None => (&f.codigo[..], None) };
        let sitio = sitio.filter(|n| *n != 0 || !antes.is_empty() || entra.is_some());
        if let (Some(n), Some((_, g))) = (sitio, &mut grafo) {
            for s in antes {
                if let Que::Hace(t) = &s.que {
                    *o += &format!("        {t};\n");
                }
            }
            escribe(g, n, o);
        } else {
            let mut g = Grafo::nuevo(&f.codigo);
            escribe(&mut g, 0, o);
            sobras(&g, &f.codigo, o);
        }
        *o += "    }\n";
    }
    if let Some((f, g)) = &grafo {
        let mut t = String::new();
        for x in f.propiedades.iter().filter(|x| x.marcas & PARAMETRO == 0) {
            t += &format!("    var {}: {};\n", x.nombre, x.tipo);
        }
        if !t.is_empty() {
            *o += &format!("\n    // Variables que comparten los eventos.\n{t}");
        }
        sobras(g, &f.codigo, o);
    }
}
/// Desde una entrada, y después cada sitio donde sigue una acción que tarda.
fn escribe(g: &mut Grafo, entrada: u32, o: &mut String) {
    let (mut cola, mut hechas) = (vec![entrada], BTreeSet::new());
    while let Some(n) = cola.pop() {
        if !hechas.insert(n) {
            continue;
        }
        if n != entrada {
            *o += &format!("      al_terminar L_{n}:\n");
        }
        // El grafo empieza saltando a la entrada: 0 significa que no se sabe cuál.
        match g.desde(n, 2) {
            Ok(t) => {
                t.lineas.iter().for_each(|l| { *o += l; o.push('\n') });
                cola.extend(t.luego.into_iter().rev());
            }
            Err(e) => *o += &format!("        // Sin ordenar en bloques ({e}): las sentencias van al final.\n"),
        }
        if hechas.len() > 500 || o.len() > 64 << 20 {
            *o += "        // Hay más continuaciones que no se escriben.\n";
            break;
        }
    }
}
/// Lo que ninguna entrada alcanza también se entrega.
fn sobras(g: &Grafo, v: &[Sentencia], o: &mut String) {
    let l = seguidas(v, |i| !g.vistas[i] && !matches!(v[i].que, Que::Devuelve(_) | Que::Calcula(_) | Que::Saca | Que::Salta(_)), 2);
    if !l.is_empty() {
        *o += &format!("\n        /* Sentencias a las que no se vio llegar:\n{}\n        */\n", l.join("\n").replace("*/", "* /"));
    }
}
