//! Etapa 5 para código nativo: fuentes, cabeceras y archivo de compilación.
//!
//! Toda cabecera incluye solo `comun.h`, así que no puede haber ciclos.
use crate::grafo::Indice;
use crate::material::*;
use crate::proyecto::*;
use crate::rutas::Rutas;
use crate::texto::*;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub struct Pieza1 {
    pub ruta: String,
    pub texto: String,
    /// (dirección, ini, fin, comentada)
    pub sitios: Vec<(u64, u32, u32, bool)>,
}

fn guarda(ruta: &str) -> String {
    format!("LEV_{}", ruta.chars().map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_uppercase() } else { '_' }).collect::<String>())
}

/// `// ` en cada línea, sin que una barra final alcance a la siguiente.
fn comentar(t: &str) -> String {
    let mut s = String::with_capacity(t.len() + t.len() / 8 + 8);
    for l in t.lines() {
        s.push_str("// ");
        s.push_str(l.trim_end_matches('\r'));
        if l.trim_end().ends_with(['\\', '/']) { s.push_str(" .") }
        s.push('\n');
    }
    s
}

enum Cuerpo {
    Definicion { texto: String, proto: String },
    Comentario(String),
}
struct Escrita {
    nombre: String,
    cuerpo: Cuerpo,
    cita: BTreeSet<String>,
}

fn citados(t: &str, s: &mut BTreeSet<String>) {
    piezas(t).into_iter().filter(|p| p.0 == Pieza::Nombre).for_each(|p| { s.insert(t[p.1].to_string()); });
}

/// Traducción de nombres para el texto de cada función: la general y las particulares de cada una.
pub struct Traduccion {
    pub general: FxHashMap<String, String>,
    pub particular: FxHashMap<u32, FxHashMap<String, String>>,
    /// Funciones cuyo texto puede referirse a dos funciones distintas con el mismo nombre.
    pub dudosas: FxHashSet<u32>,
}
impl Traduccion {
    pub fn de(&self, k: Option<u32>, n: &str) -> Option<&str> {
        k.and_then(|k| self.particular.get(&k)?.get(n)).or_else(|| self.general.get(n)).map(|s| s.as_str())
    }
}

/// `mods`: módulos de esta unidad con su número en el proyecto. Rellena `Modulo::archivos`.
#[allow(clippy::too_many_arguments)]
pub fn unidad(i: &Indice, mods: &mut [Modulo], nombres: &[String], tr: &Traduccion, notas_f: &[String], tipos: &[Tipo], raiz: &str, juntas: &FxHashSet<String>, rutas: &mut Rutas, notas: &mut Vec<String>) -> Vec<Pieza1> {
    let general = |n: &str| tr.de(None, n);
    // Textos definitivos.
    let esc: Vec<Escrita> = i.f.par_iter().enumerate().map(|(k, f)| {
        let k = k as u32;
        let nombre = nombres[k as usize].clone();
        let t = renombrar(&f.texto, |n| tr.de(Some(k), n));
        let mut cita = BTreeSet::new();
        let cuerpo = match (f.estado == EstadoTexto::Completo && !tr.dudosas.contains(&k)).then(|| prototipo(&t, &nombre)).flatten() {
            Some(proto) => { citados(&t, &mut cita); Cuerpo::Definicion { texto: t, proto } }
            None => Cuerpo::Comentario(f.texto.clone()),
        };
        Escrita { nombre, cuerpo, cita }
    }).collect();
    let mut de_mod = vec![0u32; i.f.len()];
    for (m, x) in mods.iter().enumerate() { x.funciones.iter().filter_map(|d| i.pos.get(d)).for_each(|k| de_mod[*k as usize] = m as u32) }
    // El arranque lo pone el compilador. Las bibliotecas reconocidas por su nombre se enlazan, salvo que el
    // programa ya enlace otras: lo que aun así lleva dentro (plantillas de C++) no está en ninguna.
    let compila: Vec<bool> = mods.iter().map(|m| match m.origen {
        Origen::Arranque => false,
        Origen::Biblioteca => !i.u.importaciones.is_empty() || m.funciones.iter().filter_map(|d| i.pos.get(d)).any(|k| i.f[*k as usize].origen_nombre == OrigenNombre::Inventado),
        _ => true,
    }).collect();
    let def: FxHashMap<&str, u32> = esc.iter().enumerate().map(|(k, e)| (e.nombre.as_str(), k as u32)).collect();

    // Datos: en el módulo que los usa si es uno solo; si no, en `datos.c`.
    let mut dat: Vec<(&Dato, String, String)> = vec![];
    let mut vistos: FxHashSet<&str> = FxHashSet::default();
    let mut ds: Vec<&Dato> = i.u.datos.iter().filter(|d| !d.definicion.is_empty()).collect();
    ds.sort_by_key(|d| d.dir);
    for d in ds {
        if !es_nombre(&d.nombre) || def.contains_key(d.nombre.as_str()) || !vistos.insert(&d.nombre) {
            notas.push(format!("No se emite el dato {:#x} («{}»): su nombre no es válido o se repite.", d.dir, para_comentario(&d.nombre)));
            continue;
        }
        let t = renombrar(&d.definicion, general);
        let decl = if d.declaracion.is_empty() {
            let fin = piezas(&t).into_iter().find(|p| matches!(&t[p.1.clone()], "=" | ";")).map_or(t.len(), |p| p.1.start);
            t[..fin].trim().to_string()
        } else { renombrar(d.declaracion.trim().trim_end_matches(';'), general) };
        dat.push((d, t, decl));
    }
    let dn: FxHashMap<&str, usize> = dat.iter().enumerate().map(|(k, d)| (d.0.nombre.as_str(), k)).collect();
    let nm = mods.len();
    let mut usa_dato: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); dat.len()];
    for (k, e) in esc.iter().enumerate() {
        let m = de_mod[k] as usize;
        if compila[m] { e.cita.iter().filter_map(|c| dn.get(c.as_str())).for_each(|d| { usa_dato[*d].insert(m); }) }
    }
    let citas_dato: Vec<BTreeSet<String>> = dat.iter().map(|d| { let mut s = BTreeSet::new(); citados(&d.1, &mut s); s.remove(&d.0.nombre); s }).collect();
    // Un dato que apunta a otro obliga a que ese otro sea visible: basta con declararlo en `datos.h`.
    let mut casa: Vec<usize> = usa_dato.iter().map(|u| if u.len() == 1 { *u.first().unwrap() } else { nm }).collect();
    for (k, c) in citas_dato.iter().enumerate() {
        for d in c.iter().filter_map(|c| dn.get(c.as_str())) { if casa[*d] != casa[k] { casa[*d] = nm } }
    }
    // Lo que cada módulo (y `datos.c`, el último) toma de otros.
    let mut usa: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nm + 1];
    let mut fuera = vec![false; i.f.len()];
    let mut anota = |m: usize, c: &BTreeSet<String>| for x in c {
        if let Some(k) = def.get(x.as_str()) { let o = de_mod[*k as usize] as usize; if o != m { usa[m].insert(o); fuera[*k as usize] = true } }
        if let Some(d) = dn.get(x.as_str()) && casa[*d] == nm && m != nm { usa[m].insert(nm); }
    };
    for (k, e) in esc.iter().enumerate() { if compila[de_mod[k] as usize] { anota(de_mod[k] as usize, &e.cita) } }
    for (k, c) in citas_dato.iter().enumerate() { anota(casa[k], c) }
    let exp: FxHashSet<u64> = i.u.exportaciones.iter().map(|e| e.dir).collect();

    let base: Vec<String> = mods.iter().map(|m| rutas.unica(&format!("{raiz}{}/{}.c", match m.origen { Origen::Biblioteca => "biblioteca", Origen::Arranque => "arranque", _ => "src" }, m.nombre))).collect();
    let cab: Vec<Option<String>> = (0..nm).map(|m| (compila[m] && mods[m].funciones.iter().filter_map(|d| i.pos.get(d)).any(|k| fuera[*k as usize] || exp.contains(&i.f[*k as usize].dir))).then(|| rutas.unica(&format!("{raiz}include/{}.h", mods[m].nombre)))).collect();
    let datos_h = (0..dat.len()).any(|k| casa[k] == nm).then(|| rutas.unica(&format!("{raiz}include/datos.h")));
    let corta = |r: &str| r.rsplit('/').next().unwrap_or(r).to_string();
    // Quien la llama ya cuenta con su firma, aunque el cuerpo no se dé por bueno.
    let sin_recuperar = |k: u32| {
        let (f, e) = (i.f[k as usize], &esc[k as usize]);
        if f.firma.is_empty() { format!("int64_t {}()", e.nombre) } else { renombrar(&f.firma, |n| tr.de(Some(k), n)) }
    };
    let proto = |k: u32| match &esc[k as usize].cuerpo {
        Cuerpo::Definicion { proto, .. } => format!("{proto};"),
        // Sin firma conocida: declaración sin parámetros, que en C17 admite cualquier llamada.
        Cuerpo::Comentario(_) => format!("{};{}", sin_recuperar(k), if i.f[k as usize].firma.is_empty() { " /* firma desconocida */" } else { "" }),
    };
    let incluye = |s: &mut String, m: usize| {
        for o in &usa[m] {
            if *o == nm { let _ = writeln!(s, "#include \"datos.h\""); } else if let Some(c) = &cab[*o] { let _ = writeln!(s, "#include \"{}\"", corta(c)); }
        }
    };
    // Quien mira la pila de quien lo llama no puede integrarse en otra función.
    let sin_integrar = |k: u32| i.f[k as usize].texto.contains("pila_al_entrar");
    // Lo que el cargador llama antes de la función principal y después de ella.
    let mut solas: FxHashMap<u32, &str> = FxHashMap::default();
    for (n, a) in [(".init_array", "constructor"), (".fini_array", "destructor")] {
        for s in i.u.secciones.iter().filter(|s| s.nombre == n) {
            for (_, d) in i.u.punteros.iter().filter(|p| (s.dir..s.dir.saturating_add(s.tam)).contains(&p.0)) {
                if let Some(k) = i.pos.get(d).filter(|k| compila[de_mod[**k as usize] as usize]) { solas.entry(*k).or_insert(a); }
            }
        }
    }
    // Lo que se cita de un módulo que no se compila no tiene cabecera: se declara donde se usa.
    // Un dato que apunta a algo así (las tablas de arranque) debe enlazar aunque no exista.
    let sueltas = |s: &mut String, m: usize, ks: &[u32], mas: &[&BTreeSet<String>]| {
        let debil = if ks.is_empty() { " __attribute__((weak));" } else { ";" };
        let c: BTreeSet<u32> = ks.iter().map(|k| &esc[*k as usize].cita).chain(mas.iter().copied()).flatten().filter_map(|c| def.get(c.as_str()).copied()).filter(|k| !compila.get(m).copied().unwrap_or(true) || !compila[de_mod[*k as usize] as usize]).collect();
        for k in c.into_iter().filter(|k| es_nombre(&esc[*k as usize].nombre)) { let p = proto(k); let _ = writeln!(s, "{}{debil}", p.strip_prefix("static ").unwrap_or(&p).split(';').next().unwrap_or_default()); }
    };
    let principal = i.posicion(i.u.principal).filter(|_| !def.contains_key("main") && i.u.clase == ClaseUnidad::Ejecutable);

    let mut r: Vec<Pieza1> = (0..nm).into_par_iter().flat_map_iter(|m| {
        let x = &mods[m];
        let ks: Vec<u32> = x.funciones.iter().filter_map(|d| i.pos.get(d).copied()).collect();
        let mut s = String::new();
        let _ = writeln!(s, "/* {} · {} funciones · módulo {} */\n#include \"comun.h\"", para_comentario(&x.nombre), ks.len(), x.certeza.texto());
        if !compila[m] { let _ = writeln!(s, "/* Solo como referencia: no se compila, lo aporta {}. */", if x.origen == Origen::Arranque { "el compilador" } else { "la biblioteca enlazada" }); }
        if let Some(c) = &cab[m] { let _ = writeln!(s, "#include \"{}\"", corta(c)); }
        incluye(&mut s, m);
        s.push('\n');
        sueltas(&mut s, m, &ks, &(0..dat.len()).filter(|d| casa[*d] == m).map(|d| &citas_dato[d]).collect::<Vec<_>>());
        if compila[m] {
            let dentro: Vec<u32> = ks.iter().copied().filter(|k| !fuera[*k as usize] && !exp.contains(&i.f[*k as usize].dir) && es_nombre(&esc[*k as usize].nombre)).collect();
            // La definición hereda el `static` de esta declaración y su texto queda intacto.
            for k in &dentro { let p = proto(*k); let _ = writeln!(s, "{}{p}", if p.starts_with("static ") || p.starts_with("extern ") { "" } else { "static " }); }
            let con: Vec<String> = ks.iter().filter_map(|k| Some((k, solas.get(k)?))).filter(|(k, _)| es_nombre(&esc[**k as usize].nombre)).map(|(k, a)| format!("{} __attribute__(({a}));", proto(*k).split(';').next().unwrap_or_default().trim_start_matches("static "))).collect();
            let con: Vec<String> = con.into_iter().chain(ks.iter().filter(|k| sin_integrar(**k) && matches!(esc[**k as usize].cuerpo, Cuerpo::Definicion { .. })).map(|k| format!("{} __attribute__((noinline));", proto(*k).trim_end_matches(';').trim_start_matches("static ")))).collect();
            for p in &con { let _ = writeln!(s, "{p}"); }
            if !dentro.is_empty() || !con.is_empty() { s.push('\n') }
            let mios: Vec<usize> = (0..dat.len()).filter(|d| casa[*d] == m).collect();
            for d in &mios { let _ = writeln!(s, "extern {};", dat[*d].2.trim_start_matches("static ")); }
            for d in &mios { let _ = writeln!(s, "/* {:#x} */\n{}", dat[*d].0.dir, dat[*d].1.trim_start_matches("static ")); }
            if !mios.is_empty() { s.push('\n') }
        }
        let mut st = vec![];
        for k in ks {
            let (f, e) = (i.f[k as usize], &esc[k as usize]);
            let _ = writeln!(s, "/* {:#x}{}{} */", f.dir, if notas_f[k as usize].is_empty() { "" } else { " · " }, para_comentario(&notas_f[k as usize]));
            let ini = s.len() as u32;
            match &e.cuerpo {
                Cuerpo::Definicion { texto, .. } => {
                    s.push_str(texto);
                    st.push((f.dir, ini, s.len() as u32, false));
                    s.push_str(if s.ends_with('\n') { "\n" } else { "\n\n" });
                }
                Cuerpo::Comentario(t) => {
                    s.push_str(&comentar(t));
                    st.push((f.dir, ini, s.len() as u32, true));
                    if compila[m] && es_nombre(&e.nombre) { let _ = writeln!(s, "{} {{ __builtin_trap(); /* no recuperada: véase el comentario */ }}", sin_recuperar(k)); }
                    s.push('\n');
                }
            }
        }
        if let Some(p) = principal && de_mod[p as usize] as usize == m && let Some(t) = arranque(&esc[p as usize]) { s.push_str(&t) }
        let mut v = vec![Pieza1 { ruta: base[m].clone(), texto: s, sitios: st }];
        if let Some(c) = &cab[m] {
            let g = guarda(&corta(c));
            let mut h = format!("#ifndef {g}\n#define {g}\n#include \"comun.h\"\n\n");
            for d in &x.funciones {
                if let Some(k) = i.pos.get(d) && (fuera[*k as usize] || exp.contains(d)) && es_nombre(&esc[*k as usize].nombre) {
                    let p = proto(*k);
                    // Si otro módulo la usa, el nuestro no puede dejarla privada.
                    let _ = writeln!(h, "{}", p.strip_prefix("static ").unwrap_or(&p));
                }
            }
            h.push_str("\n#endif\n");
            v.push(Pieza1 { ruta: c.clone(), texto: h, sitios: vec![] });
        }
        v
    }).collect();
    for (m, x) in mods.iter_mut().enumerate() { x.archivos = [Some(base[m].clone()), cab[m].clone()].into_iter().flatten().collect() }

    let mut fuentes: Vec<String> = (0..nm).filter(|m| compila[*m]).map(|m| base[m][raiz.len()..].to_string()).collect();
    if let Some(h) = datos_h {
        let c = rutas.unica(&format!("{raiz}src/datos.c"));
        let mut s = String::from("/* Datos que usan varios módulos. */\n#include \"comun.h\"\n#include \"datos.h\"\n");
        incluye(&mut s, nm);
        s.push('\n');
        sueltas(&mut s, nm, &[], &(0..dat.len()).filter(|d| casa[*d] == nm).map(|d| &citas_dato[d]).collect::<Vec<_>>());
        let mut x = String::from("#ifndef LEV_DATOS_H\n#define LEV_DATOS_H\n#include \"comun.h\"\n\n");
        for d in (0..dat.len()).filter(|d| casa[*d] == nm) {
            let _ = writeln!(x, "extern {};", dat[d].2.trim_start_matches("static "));
            let _ = writeln!(s, "/* {:#x} */\n{}", dat[d].0.dir, dat[d].1.trim_start_matches("static "));
        }
        x.push_str("\n#endif\n");
        fuentes.push(c[raiz.len()..].to_string());
        r.push(Pieza1 { ruta: c, texto: s, sitios: vec![] });
        r.push(Pieza1 { ruta: h, texto: x, sitios: vec![] });
    }
    let com = format!("/* Lo que necesitan todos los módulos. */\n#ifndef LEV_COMUN_H\n#define LEV_COMUN_H\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n{}\n{}\n#endif\n", if i.u.usa_tipos { "#include \"tipos.h\"\n" } else { "" }, i.u.preludio);
    r.push(Pieza1 { ruta: rutas.unica(&format!("{raiz}include/comun.h")), texto: com, sitios: vec![] });
    if !tipos.is_empty() || i.u.usa_tipos { r.push(Pieza1 { ruta: rutas.unica(&format!("{raiz}include/tipos.h")), texto: cabecera_tipos(tipos, i.u.usa_tipos), sitios: vec![] }) }
    fuentes.sort();
    r.push(Pieza1 { ruta: rutas.unica(&format!("{raiz}CMakeLists.txt")), texto: cmake(i.u, raiz, juntas, &fuentes), sitios: vec![] });
    let sin: Vec<&Escrita> = esc.iter().filter(|e| matches!(e.cuerpo, Cuerpo::Comentario(_))).collect();
    if !sin.is_empty() {
        notas.push(format!("{} funciones de {} no tienen una definición completa en C: su texto queda como comentario y llamarlas detiene el programa ({}{}).", sin.len(), para_comentario(&i.u.nombre), sin.iter().take(8).map(|e| para_comentario(&e.nombre)).collect::<Vec<_>>().join(", "), if sin.len() > 8 { "…" } else { "" }));
    }
    let saltos: Vec<_> = i.f.iter().filter(|f| !f.saltos_sin_resolver.is_empty()).collect();
    if !saltos.is_empty() {
        notas.push(format!("{} funciones de {} tienen un salto calculado cuyos destinos no se conocen: si la ejecución llega a él, el programa se detiene ({}{}).", saltos.len(), para_comentario(&i.u.nombre), saltos.iter().take(8).map(|f| format!("{} en {:#x}", para_comentario(&nombres[i.pos[&f.dir] as usize]), f.saltos_sin_resolver[0])).collect::<Vec<_>>().join(", "), if saltos.len() > 8 { "…" } else { "" }));
    }
    r
}

/// `main` que cede el control a la función principal con sus argumentos.
fn arranque(e: &Escrita) -> Option<String> {
    let Cuerpo::Definicion { proto, .. } = &e.cuerpo else { return None };
    let a = proto.find(&format!("{}(", e.nombre))? + e.nombre.len() + 1;
    let ps = proto[a..].strip_suffix(')')?.trim();
    let ps: Vec<&str> = if ps.is_empty() || ps == "void" { vec![] } else { ps.split(',').collect() };
    if ps.iter().any(|p| p.contains("...") || p.contains('(')) { return None }
    let args: Vec<String> = ps.iter().enumerate().map(|(k, p)| match (k, p.contains(['*', '['])) {
        (0, false) => "argc".into(),
        (1 | 2, t) => format!("({}){}", if t { "void *" } else { "uint64_t" }, ["argv", "envp"][k - 1]),
        _ => "0".into(),
    }).collect();
    let tipo = proto[..a - e.nombre.len() - 1].trim();
    let escalar = !tipo.contains('*') && tipo.split(' ').all(|t| matches!(t, "int" | "unsigned" | "long" | "static") || t.ends_with("_t"));
    let ll = format!("{}({})", e.nombre, args.join(", "));
    Some(format!("/* Añadido: el arranque de C entra por aquí. */\nint main(int argc, char **argv, char **envp)\n{{\n    (void)argc, (void)argv, (void)envp;\n    {}\n}}\n", if escalar { format!("return (int){ll};") } else { format!("{ll};\n    return 0;") }))
}

pub fn cabecera_tipos(ts: &[Tipo], usados: bool) -> String {
    let mut s = format!("/* Tipos deducidos de los accesos a memoria. {}\n   El tamaño es el mínimo visto; «relleno» es lo que ninguna función toca. */\n#ifndef LEV_TIPOS_H\n#define LEV_TIPOS_H\n#include <stddef.h>\n#include <stdint.h>\n\n", if usados { "El código los usa: cambiar un desplazamiento cambia lo que hace." } else { "El código no depende de ellos: documentan qué hay en cada desplazamiento." });
    if usados { s.push_str("/* La misma dirección puede verse con dos tipos de puntero. Entre enteros y punteros la conversión se escribe siempre. */\n#if defined(__GNUC__)\n#pragma GCC diagnostic ignored \"-Wincompatible-pointer-types\"\n#endif\n\n") }
    for t in ts.iter().filter(|t| !matches!(t.clase, ClaseTipo::Enumeracion { .. })) { let _ = writeln!(s, "struct {};", t.nombre); }
    for t in ts {
        if let ClaseTipo::Enumeracion { valores } = &t.clase {
            let _ = writeln!(s, "\n/* {} */\nenum {} {{ {} }};", t.certeza.texto(), t.nombre, valores.iter().map(|v| format!("{}_{v} = {v}", t.nombre)).collect::<Vec<_>>().join(", "));
            continue;
        }
        let _ = write!(s, "\n/* {}", t.certeza.texto());
        if let Some(b) = t.base.and_then(|b| ts.get(b as usize)) { let _ = write!(s, "; deriva de {}", b.nombre); }
        if let Some(n) = t.tam_reservado { let _ = write!(s, "; se reservan {n} bytes"); }
        let _ = writeln!(s, " */\n#pragma pack(push, 1)\nstruct {} {{", t.nombre);
        let mut d = 0;
        let mut comprueba = String::new();
        for c in &t.campos {
            if c.desp < d { continue }
            if usados { let _ = writeln!(comprueba, "_Static_assert(offsetof(struct {}, {}) == {:#x}, \"desplazamiento\");", t.nombre, c.nombre, c.desp); }
            if c.desp > d { let _ = writeln!(s, "    uint8_t relleno_{d:x}[{:#x}];", c.desp - d); }
            let ty = match &c.tipo {
                TipoCampo::Puntero(Some(k)) if ts.get(*k as usize).is_some() => format!("struct {} *", ts[*k as usize].nombre),
                TipoCampo::Puntero(_) => "void *".into(),
                TipoCampo::Flotante => if c.ancho == 4 { "float " } else { "double " }.into(),
                TipoCampo::Entero { con_signo } => format!("{}int{}_t ", if *con_signo == Some(true) { "" } else { "u" }, c.ancho as u32 * 8),
            };
            let veces = if c.elementos > 1 { format!("[{}]", c.elementos) } else { String::new() };
            let _ = writeln!(s, "    {ty}{}{veces}; /* +{:#x}: {} lecturas, {} escrituras, {} funciones{}{} */", c.nombre, c.desp, c.lecturas, c.escrituras, c.funciones, c.serie.map_or(String::new(), |e| format!("; serie de paso {e}")), if c.otros_anchos.is_empty() { String::new() } else { format!("; también con {:?} bytes", c.otros_anchos) });
            d = c.desp + c.ancho as u64 * c.elementos.max(1) as u64;
        }
        if let Some(n) = t.tam_reservado.filter(|n| *n > d) { let _ = writeln!(s, "    uint8_t relleno_{d:x}[{:#x}];", n - d); d = n }
        if d == 0 { let _ = writeln!(s, "    uint8_t vacio;"); }
        let _ = writeln!(s, "}};\n#pragma pack(pop)");
        if d > 0 { let _ = writeln!(s, "_Static_assert(sizeof(struct {}) == {d:#x}, \"tamaño\");", t.nombre); }
        s.push_str(&comprueba);
    }
    s.push_str("\n#endif\n");
    s
}

pub fn nombre_proyecto(s: &str) -> String {
    let b = s.rsplit(['/', '\\']).next().unwrap_or(s);
    let r = a_nombre(b.split('.').next().unwrap_or(b));
    if r.is_empty() { "proyecto".into() } else { r }
}

/// Nombre de archivo en minúsculas, sin carpetas.
pub fn archivo(s: &str) -> String {
    s.rsplit(['/', '\\']).next().unwrap_or(s).to_lowercase()
}

/// Qué unidades cargan a otras del mismo material: (la que usa, la biblioteca).
pub fn hermanas(m: &Material) -> BTreeSet<(usize, usize)> {
    let mut de: FxHashMap<String, Vec<usize>> = FxHashMap::default();
    for (k, u) in m.unidades.iter().enumerate().filter(|x| x.1.clase == ClaseUnidad::Biblioteca) { de.entry(archivo(&u.nombre)).or_default().push(k) }
    let mut r = BTreeSet::new();
    for (k, u) in m.unidades.iter().enumerate() {
        for n in u.enlaza.iter().chain(u.importaciones.iter().map(|i| &i.biblioteca)).collect::<BTreeSet<_>>() {
            // Con dos bibliotecas del mismo nombre no se sabe cuál es.
            if let Some([b]) = de.get(&archivo(n)).map(|v| &v[..]) && *b != k { r.insert((k, *b)); }
        }
    }
    r
}

fn cmake(u: &Unidad, raiz: &str, juntas: &FxHashSet<String>, fuentes: &[String]) -> String {
    let n = if raiz.is_empty() { nombre_proyecto(&u.nombre) } else { raiz.trim_end_matches('/').to_string() };
    // libm.so.6 -> m; las del propio C no hacen falta.
    let bib: BTreeSet<&str> = u.importaciones.iter().map(|i| &i.biblioteca).chain(&u.enlaza).filter(|b| !juntas.contains(&archivo(b))).filter_map(|b| b.strip_prefix("lib")?.split(".so").next()).filter(|b| !matches!(*b, "c" | "gcc_s") && !b.is_empty() && b.bytes().all(|c| c.is_ascii_alphanumeric() || b"_-+.".contains(&c))).collect();
    let mut s = format!("cmake_minimum_required(VERSION 3.16)\nproject({n} C)\nset(CMAKE_C_STANDARD 17)\nset(CMAKE_C_EXTENSIONS ON)\n\n{}\n", match u.clase { ClaseUnidad::Ejecutable => format!("add_executable({n}"), ClaseUnidad::Biblioteca => format!("add_library({n} SHARED") });
    fuentes.iter().for_each(|f| { let _ = writeln!(s, "    {f}"); });
    let _ = write!(s, ")\n{}target_include_directories({n} PRIVATE include)\n# El C recuperado supone enteros que dan la vuelta y accesos a memoria con cualquier tipo.\nif(CMAKE_C_COMPILER_ID MATCHES \"GNU|Clang\")\n    target_compile_options({n} PRIVATE -fwrapv -fno-strict-aliasing -fno-delete-null-pointer-checks -Wno-builtin-declaration-mismatch{})\nendif()\n", if u.clase == ClaseUnidad::Ejecutable { format!("# El original puede guardar direcciones en 32 bits: el programa debe quedar en posiciones bajas.\nset_target_properties({n} PROPERTIES POSITION_INDEPENDENT_CODE OFF)\nif(CMAKE_C_COMPILER_ID MATCHES \"GNU|Clang\" AND NOT APPLE)\n    target_link_options({n} PRIVATE -no-pie)\nendif()\n") } else { format!("# Cada binario usa sus propios datos y funciones aunque otro tenga los mismos nombres.\nset_target_properties({n} PROPERTIES PREFIX \"\")\nif(UNIX AND NOT APPLE)\n    target_link_options({n} PRIVATE -Wl,-Bsymbolic)\nendif()\n") }, if u.clase == ClaseUnidad::Ejecutable { " -fno-pie" } else { "" });
    if !bib.is_empty() { let _ = writeln!(s, "target_link_libraries({n} PRIVATE {})", bib.into_iter().collect::<Vec<_>>().join(" ")); }
    s
}

/// Dependencias entre módulos por llamadas y citas.
pub fn dependencias(i: &Indice, mods: &mut [Modulo], primero: u32) {
    let mut de = vec![0u32; i.f.len()];
    for (m, x) in mods.iter().enumerate() { x.funciones.iter().filter_map(|d| i.pos.get(d)).for_each(|k| de[*k as usize] = m as u32) }
    let mut u: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for k in 0..i.f.len() {
        for (a, _) in i.llama[k].iter().chain(&i.cita[k]) { if de[*a as usize] != de[k] { u.entry(de[k]).or_default().insert(de[*a as usize] + primero); } }
    }
    for (m, s) in u { mods[m as usize].usa = s.into_iter().collect() }
}
