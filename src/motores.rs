//! Motores para formatos que conservan código de alto nivel (Java, Android, .NET, Python, JavaScript).
//! Su salida no pasa por el verificador: se entrega marcada como «sin verificar».
use anyhow::{anyhow, bail, Context, Result};
use lev_comun::grafo::{guiones, renombrar::de_local, Obra};
use lev_comun::{Pedidos, Rechazos};
use lev_proyecto::material::{ArchivoFuente, Unidad};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Component, Path};

pub struct Salida {
    pub lenguaje: &'static str,
    pub archivos: usize,
    pub notas: Vec<String>,
    /// Los mismos archivos para el reconstructor de proyectos; lo retira quien lo usa.
    pub unidad: Option<Box<Unidad>>,
    /// Lo que se sabe del programa, con los archivos tal como se han escrito. También lo retira quien lo usa.
    pub grafo: Option<Box<Obra>>,
    /// Huella del contenido: con ella se guardan los nombres que pone el usuario.
    pub huella: String,
    /// Nombres del usuario que no se han podido poner, y por qué.
    pub rechazos: Rechazos,
}

/// Un motor de lenguaje. Para añadir uno basta con escribir su crate y sumarlo a `MOTORES`:
/// el reconocimiento, la ficha, los paquetes y la salida se resuelven a partir de estos datos.
pub struct Motor {
    pub nombre: &'static str,
    /// Lenguaje en que se escribió el programa, para la ficha.
    pub lenguaje: &'static str,
    pub compilador: &'static str,
    /// Lenguaje del código que entrega.
    pub salida: &'static str,
    /// Nombre del formato si el contenido es suyo. Solo mira los bytes, nunca la extensión.
    pub reconocer: &'static (dyn Fn(&[u8]) -> Option<&'static str> + Sync),
    /// Formatos cuyos archivos sueltos de un mismo paquete forman un solo programa.
    pub juntar: &'static [&'static str],
    pub decompilar: &'static (dyn Fn(&[u8]) -> Result<lev_comun::Salida, String> + Sync),
    /// Lo mismo con los nombres del usuario, si el motor los pone él mismo. A los demás se les cambian en el código que entregan.
    pub renombrar: Option<Renombrar>,
}
type Renombrar = &'static (dyn Fn(&[u8], &Pedidos) -> Result<(lev_comun::Salida, Rechazos), String> + Sync);

fn en(b: &[u8], i: usize, m: &[u8]) -> bool {
    b.get(i..i + m.len()) == Some(m)
}
/// Busca solo en el índice del ZIP: un paquete puede llevar dentro otro sin comprimir, con sus propios nombres.
fn zip_con(b: &[u8], m: &[u8]) -> bool {
    let indice = || {
        let fin = memchr::memmem::rfind(b, b"PK\x05\x06")?;
        let n = u32::from_le_bytes(b.get(fin + 12..fin + 16)?.try_into().ok()?);
        b.get(fin.checked_sub(n as usize)?..fin).filter(|x| x.starts_with(b"PK\x01\x02"))
    };
    // Sin índice legible (cortado o ZIP64) vale cualquier aparición.
    en(b, 0, b"PK\x03\x04") && memchr::memmem::find(indice().unwrap_or(b), m).is_some()
}

/// Se prueban en orden: manda el primero que reconoce el contenido.
pub static MOTORES: &[Motor] = &[
    Motor {
        nombre: "lev-jvm (Android)",
        lenguaje: "Java o Kotlin",
        compilador: "D8/R8 u otro",
        salida: "Java",
        reconocer: &|b: &[u8]| if en(b, 0, b"dex\n") { Some("DEX (Android)") } else { zip_con(b, b"classes.dex").then_some("APK (Android)") },
        juntar: &[],
        decompilar: &lev_jvm::decompilar,
        renombrar: Some(&lev_jvm::decompilar_con),
    },
    Motor {
        nombre: "lev-jvm",
        lenguaje: "Java, Kotlin u otro de la JVM",
        compilador: "javac u otro",
        salida: "Java",
        // CAFEBABE lo comparten Java y Mach-O universal: el segundo campo los distingue.
        reconocer: &|b: &[u8]| if en(b, 0, &[0xca, 0xfe, 0xba, 0xbe]) && b.len() > 8 && u32::from_be_bytes([b[4], b[5], b[6], b[7]]) >= 45 {
            Some("Clase Java")
        } else {
            (zip_con(b, b"META-INF/MANIFEST.MF") && zip_con(b, b".class")).then_some("JAR (Java)")
        },
        juntar: &["Clase Java"],
        decompilar: &lev_jvm::decompilar,
        renombrar: Some(&lev_jvm::decompilar_con),
    },
    Motor {
        nombre: "lev-python",
        lenguaje: "Python",
        compilador: "CPython",
        salida: "Python (según la versión)",
        // Un número de versión seguido de \r\n.
        reconocer: &|b: &[u8]| (en(b, 2, b"\r\n") && (3000..4000).contains(&u16::from_le_bytes([b[0], b[1]]))).then_some("Python (.pyc)"),
        juntar: &["Python (.pyc)"],
        decompilar: &lev_python::decompilar,
        renombrar: None,
    },
    Motor {
        nombre: "lev-dotnet",
        lenguaje: "C#, VB.NET o F#",
        compilador: "Compilador de .NET",
        salida: "C#",
        reconocer: &|b: &[u8]| {
            if !en(b, 0, b"MZ") {
                return None;
            }
            let Ok(goblin::Object::PE(pe)) = goblin::Object::parse(b) else { return None };
            pe.header.optional_header?.data_directories.get_clr_runtime_header().is_some_and(|d| d.size > 0).then_some(".NET (PE)")
        },
        juntar: &[],
        decompilar: &lev_dotnet::decompilar,
        renombrar: Some(&lev_dotnet::decompilar_con),
    },
    Motor {
        nombre: "lev-wasm",
        lenguaje: "WebAssembly (C, C++, Rust u otro)",
        compilador: "LLVM, Emscripten u otro",
        salida: "C",
        reconocer: &|b: &[u8]| en(b, 0, b"\0asm").then_some("WebAssembly"),
        juntar: &[],
        decompilar: &lev_wasm::decompilar,
        renombrar: None,
    },
    Motor {
        nombre: "lev-lua",
        lenguaje: "Lua",
        compilador: "luac o LuaJIT",
        salida: "Lua",
        reconocer: &|b: &[u8]| {
            if en(b, 0, b"\x1bLua") {
                Some(match b.get(4) {
                    Some(0x51) => "Lua 5.1 compilado",
                    Some(0x52) => "Lua 5.2 compilado",
                    Some(0x53) => "Lua 5.3 compilado",
                    Some(0x54) => "Lua 5.4 compilado",
                    Some(0x55) => "Lua 5.5 compilado",
                    _ => "Lua compilado",
                })
            } else {
                en(b, 0, b"\x1bLJ").then_some("LuaJIT compilado")
            }
        },
        juntar: &[],
        decompilar: &lev_lua::decompilar,
        renombrar: None,
    },
    Motor {
        nombre: "lev-jsbc",
        lenguaje: "JavaScript o TypeScript",
        compilador: "Hermes o V8",
        salida: "JavaScript",
        reconocer: &lev_jsbc::reconocer,
        juntar: &[],
        decompilar: &lev_jsbc::decompilar,
        renombrar: None,
    },
    Motor {
        nombre: "lev-js",
        lenguaje: "JavaScript o TypeScript",
        compilador: "Ninguno, o un empaquetador (webpack, esbuild…)",
        salida: "JavaScript",
        reconocer: &lev_js::reconocer,
        juntar: &[lev_js::GUION, lev_js::MAPA],
        decompilar: &lev_js::decompilar,
        renombrar: None,
    },
];

/// Plugins de terceros y, aparte, los que no se pudieron cargar.
pub struct Plugins {
    pub carpeta: std::path::PathBuf,
    pub motores: Vec<Motor>,
    pub rechazados: Vec<(std::path::PathBuf, String)>,
}
/// Se cargan una vez, la primera que hacen falta.
pub static PLUGINS: std::sync::LazyLock<Plugins> = std::sync::LazyLock::new(|| {
    let carpeta = std::env::var_os("LEVIATHAN_PLUGINS").filter(|v| !v.is_empty()).map_or_else(|| crate::carpeta_datos().join("plugins"), Into::into);
    let (v, rechazados) = lev_plugins::cargar_carpeta(&carpeta);
    // Viven tanto como el programa, igual que los motores propios.
    let fijo = |t: &str| -> &'static str { t.to_string().leak() };
    let motores = v.into_iter().map(|p| {
        let p: &'static lev_plugins::Plugin = Box::leak(Box::new(p));
        let salida = fijo(&p.ficha.salida);
        Motor {
            nombre: fijo(&format!("{} (plugin)", p.ficha.nombre)),
            lenguaje: fijo(&p.ficha.lenguaje),
            compilador: fijo(&p.ficha.compilador),
            salida,
            reconocer: Box::leak(Box::new(move |b: &[u8]| p.reconocer(b).map(|k| &p.ficha.formatos[k][..]))),
            juntar: &[],
            decompilar: Box::leak(Box::new(move |b: &[u8]| {
                let mut s = p.decompilar(b)?;
                s.lenguaje = salida;
                s.notas.insert(0, format!("Lo ha recuperado el plugin «{}», ajeno a Leviathan", p.ficha.nombre));
                Ok(s)
            })),
            renombrar: None,
        }
    }).collect();
    Plugins { carpeta, motores, rechazados }
});
/// Solo se pregunta a los plugins por lo que nadie más reconoce: así ninguno suplanta a un formato conocido.
pub fn reconocer_plugin(b: &[u8]) -> Option<(&'static Motor, &'static str)> {
    PLUGINS.motores.iter().find_map(|m| Some((m, (m.reconocer)(b)?)))
}

/// Programas de otro lenguaje que lleva dentro un APK o un JAR y que su motor no lee: JavaScript de React Native
/// (compilado, o el texto de su paquete) y Lua compilado.
pub fn ajeno(ruta: &str, b: &[u8]) -> bool {
    reconocer(b).is_some_and(|(m, _)| match m.nombre {
        "lev-jsbc" | "lev-lua" => true,
        "lev-js" => ruta.ends_with(".bundle") || ruta.ends_with(".jsbundle"),
        _ => false,
    })
}

pub fn reconocer(b: &[u8]) -> Option<(&'static Motor, &'static str)> {
    MOTORES.iter().find_map(|m| Some((m, (m.reconocer)(b)?)))
}

/// Decompila varias unidades del mismo lenguaje y escribe el resultado en `destino`.
/// Una unidad ilegible se anota y no impide recuperar las demás.
///
/// `nombres`: los que ha puesto el usuario, por la huella del contenido.
pub fn decompilar(unidades: &[(String, Vec<u8>)], m: &Motor, destino: &Path, nombres: &BTreeMap<String, Pedidos>) -> Result<Salida> {
    let hs: Vec<String> = unidades.par_iter().map(|(_, b)| crate::analisis::sha256(b)).collect();
    let huella = if let [h] = &hs[..] { h.clone() } else { crate::analisis::sha256(hs.join(" ").as_bytes()) };
    let vacio = Pedidos::new();
    let pedidos = nombres.get(&huella).unwrap_or(&vacio);
    // Un motor que pone los nombres él mismo necesita ver el programa entero.
    let suyo = m.renombrar.filter(|_| unidades.len() == 1 && !pedidos.is_empty());
    let rechazos = std::sync::Mutex::new(Rechazos::new());
    let hechas: Vec<_> = unidades.par_iter().map(|(n, b)| (n, match suyo {
        Some(f) => f(b, pedidos).map(|(s, no)| { rechazos.lock().unwrap_or_else(|e| e.into_inner()).extend(no); s }),
        None => (m.decompilar)(b),
    })).collect();
    let mut t = Salida { lenguaje: "", archivos: 0, notas: vec![], unidad: None, grafo: None, huella, rechazos: rechazos.into_inner().unwrap_or_else(|e| e.into_inner()) };
    let mut sitios: Vec<String> = vec![];
    let mut todos: Vec<ArchivoFuente> = vec![];
    let mut usadas: HashSet<String> = HashSet::new();
    let mut fallos = vec![];
    let varias = unidades.len() > 1;
    let mut obra = Obra::default();
    for (n, r) in hechas {
        let s = match r {
            Ok(s) => s,
            Err(e) => {
                fallos.push(format!("{n}: {e}"));
                continue;
            }
        };
        t.lenguaje = s.lenguaje;
        t.notas.extend(s.notas.into_iter().map(|x| if varias { format!("{n}: {x}") } else { x }));
        // Un motor que no conoce el nombre del programa lo llama «programa»: aquí sí se sabe.
        let sin_nombre = s.archivos.iter().any(|a| a.ruta.starts_with("programa."));
        let mut suya = if s.grafo.vacia() { del_texto(s.archivos.iter().map(|a| (&a.ruta[..], &a.texto[..]))) } else { s.grafo };
        let mut puestas: Vec<(String, String)> = vec![];
        for a in s.archivos {
            let vieja = a.ruta.clone();
            // Un archivo suelto conserva el lugar que tenía dentro de su paquete.
            let base = Path::new(n).parent().filter(|_| varias && !a.ruta.contains('/')).map(|p| p.join(&a.ruta).to_string_lossy().into_owned());
            let ruta = if varias && sin_nombre {
                let propio = Path::new(n).with_extension("");
                let r = match a.ruta.strip_prefix("programa.") {
                    Some(e) => Path::new(n).with_extension(e),
                    None => propio.join(&a.ruta),
                };
                r.to_string_lossy().into_owned()
            } else {
                base.unwrap_or(a.ruta)
            };
            let d = escribir(destino, &ruta, a.texto.as_bytes(), &mut usadas)?;
            sitios.push(desde(&d, destino));
            puestas.push((vieja, desde(&d, destino)));
            todos.push(ArchivoFuente { ruta, texto: a.texto });
            t.archivos += 1;
        }
        situar(&mut suya, &puestas);
        if varias { obra.sumar(suya) } else { obra = suya }
    }
    if t.archivos == 0 {
        // Con un solo archivo, su nombre ya está a la vista.
        let uno = |f: &'_ String| if let [(n, _)] = unidades { f.strip_prefix(&format!("{n}: ")).unwrap_or(f).to_string() } else { f.clone() };
        bail!("no se recuperó código: {}", fallos.first().map_or("el archivo no contiene código".into(), uno));
    }
    t.notas.extend(fallos);
    if suyo.is_none() && !pedidos.is_empty() {
        // Las clases sueltas se leen una a una: el nombre que cambia en una lo usan otras.
        let (ahora, luego): (Pedidos, Pedidos) = pedidos.clone().into_iter().partition(|p| m.renombrar.is_none() || p.0.starts_with("v@"));
        t.rechazos.extend(luego.into_keys().map(|i| (i, "estas clases se han abierto sueltas: ábrelas dentro de un .jar para cambiar nombres que usan varias".into())));
        t.rechazos.extend(renombrar(&mut todos, &sitios, &mut obra, &ahora, destino, &mut t.notas)?);
    }
    t.grafo = Some(Box::new(obra));
    t.unidad = Some(Box::new(Unidad { lenguaje: t.lenguaje.to_lowercase(), archivos: todos, ..Default::default() }));
    Ok(t)
}

/// Cambia nombres en código ya escrito en `destino`. `sitios`: dónde está cada archivo, como lo cita el grafo.
pub(crate) fn renombrar(v: &mut [ArchivoFuente], sitios: &[String], o: &mut Obra, pedidos: &Pedidos, destino: &Path, notas: &mut Vec<String>) -> Result<Rechazos> {
    let archivo = |id: &str| o.hay(de_local(id).map_or(id, |x| x.0)).and_then(|n| o.ver(o.ver(n)?.archivo)).map(|a| a.nombre.clone());
    let (js, otros): (Pedidos, Pedidos) = pedidos.clone().into_iter().partition(|p| archivo(&p.0).is_some_and(|a| dinamico(&a) && !guiones::sabe(&a)));
    let antes: Vec<String> = v.iter().map(|a| a.texto.clone()).collect();
    let mut no = Rechazos::new();
    if !js.is_empty() {
        let suyos: Vec<usize> = (0..v.len()).filter(|k| dinamico(&sitios[*k]) && !guiones::sabe(&sitios[*k])).collect();
        let mut a: Vec<lev_comun::Archivo> = suyos.iter().map(|k| lev_comun::Archivo { ruta: sitios[*k].clone(), texto: std::mem::take(&mut v[*k].texto) }).collect();
        let (n, x) = lev_js::renombrar(&mut a, o, &js);
        for (k, a) in suyos.into_iter().zip(a) { v[k].texto = a.texto }
        no.extend(n);
        notas.extend(x);
    }
    if !otros.is_empty() {
        let mut t: Vec<(&str, &mut String)> = sitios.iter().map(|s| &s[..]).zip(v.iter_mut().map(|a| &mut a.texto)).collect();
        let (n, x) = lev_comun::grafo::escrito::renombrar(&mut t, o, &otros);
        no.extend(n);
        notas.extend(x);
    }
    for k in (0..v.len()).filter(|k| antes[*k] != v[*k].texto) {
        let d = destino.join(&sitios[k]);
        std::fs::write(&d, &v[k].texto).with_context(|| format!("no se pudo escribir {}", d.display()))?;
    }
    Ok(no)
}
/// Las variables de las funciones de un archivo entregado. `nodos`: los del grafo que están en él.
pub fn variables<'a>(ruta: &str, texto: &str, nodos: impl Iterator<Item = &'a lev_comun::grafo::Nodo>) -> Vec<lev_comun::grafo::escrito::Variable> {
    if dinamico(ruta) && !guiones::sabe(ruta) { return lev_js::variables(&lev_comun::Archivo { ruta: ruta.into(), texto: texto.into() }, nodos) }
    lev_comun::grafo::escrito::variables(ruta, texto, nodos)
}
/// Lo que se puede saber leyendo el código entregado, si el motor no lo dice él mismo.
pub(crate) fn del_texto<'a>(v: impl Iterator<Item = (&'a str, &'a str)>) -> Obra {
    let (js, otros): (Vec<_>, Vec<_>) = v.partition(|a| dinamico(a.0) && !guiones::sabe(a.0));
    let mut o = guiones::grafo(otros.into_iter());
    if !js.is_empty() { o.sumar(lev_js::grafo(&js.into_iter().map(|(r, t)| lev_comun::Archivo { ruta: r.into(), texto: t.into() }).collect::<Vec<_>>())) }
    o
}
/// Lenguajes en los que un módulo se llama como su archivo.
fn dinamico(ruta: &str) -> bool {
    ruta.rsplit_once('.').is_some_and(|x| ["js", "mjs", "cjs", "jsx", "ts", "tsx", "mts", "cts", "py", "lua"].contains(&x.1))
}
pub(crate) fn desde(p: &Path, base: &Path) -> String {
    p.strip_prefix(base).unwrap_or(p).to_string_lossy().replace('\\', "/")
}
/// Pone los archivos del grafo donde se han escrito. `v`: (ruta que les dio el motor, la definitiva).
fn situar(o: &mut Obra, v: &[(String, String)]) {
    if v.iter().all(|x| x.0 == x.1) { return }
    let nuevas: HashMap<&str, &str> = v.iter().map(|x| (&x.0[..], &x.1[..])).collect();
    o.mudar(|r| nuevas.get(r).map(|x| x.to_string()));
    let sin = |r: &str| r.rsplit_once('.').map_or(r, |x| x.0).to_string();
    match v {
        [(a, b)] if dinamico(a) => o.renombrar_modulo(&sin(a), &sin(b), "/"),
        // Todos cuelgan de una carpeta nueva.
        [(a, b), ..] if dinamico(a) => if let Some(c) = b.strip_suffix(a.as_str()) { o.colgar(c) },
        _ => {}
    }
}

pub(crate) fn escribir(destino: &Path, ruta: &str, datos: &[u8], usadas: &mut HashSet<String>) -> Result<std::path::PathBuf> {
    let p = Path::new(ruta);
    if !p.components().all(|c| matches!(c, Component::Normal(_))) {
        return Err(anyhow!("ruta no válida en el resultado: {ruta}"));
    }
    let mut d = destino.join(p);
    // En sistemas que no distinguen mayúsculas, dos nombres así serían el mismo archivo.
    let mut k = 1;
    while !usadas.insert(d.to_string_lossy().to_lowercase()) {
        k += 1;
        let n = p.file_stem().unwrap_or_default().to_string_lossy();
        let e = p.extension().map_or(String::new(), |e| format!(".{}", e.to_string_lossy()));
        d = destino.join(p.with_file_name(format!("{n}_{k}{e}")));
    }
    std::fs::create_dir_all(d.parent().unwrap_or(destino))?;
    std::fs::write(&d, datos).with_context(|| format!("no se pudo escribir {}", d.display()))?;
    Ok(d)
}

/// Cómo se guarda una `Salida`: sin la unidad, que ya la ha gastado el reconstructor.
pub(crate) mod guardar {
    use super::Salida;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    pub fn serialize<S: Serializer>(x: &Salida, s: S) -> Result<S::Ok, S::Error> {
        (x.lenguaje, x.archivos, &x.notas, &x.huella, &x.rechazos).serialize(s)
    }
    pub fn deserialize<'d, D: Deserializer<'d>>(d: D) -> Result<Salida, D::Error> {
        let (l, archivos, notas, huella, rechazos) = <(String, usize, Vec<String>, String, super::Rechazos)>::deserialize(d)?;
        // Los nombres de los lenguajes son pocos y viven tanto como el programa.
        static VISTOS: std::sync::Mutex<Vec<&'static str>> = std::sync::Mutex::new(vec![]);
        let mut v = VISTOS.lock().unwrap_or_else(|e| e.into_inner());
        let lenguaje = v.iter().find(|x| **x == l).copied().unwrap_or_else(|| { let l: &'static str = l.leak(); v.push(l); l });
        Ok(Salida { lenguaje, archivos, notas, unidad: None, grafo: None, huella, rechazos })
    }
}
