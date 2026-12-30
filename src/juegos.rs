//! Juegos: su motor guarda el código y los recursos en contenedores propios, repartidos en varios archivos.
use crate::analisis::Control;
use crate::motores::{escribir, Salida};
use lev_comun::grafo::Clase;
use anyhow::Result;
use lev_juegos::unreal::suelto::Contenedor;
use lev_juegos::{Arbol, Deteccion, Motor};
use lev_proyecto::material::{ArchivoFuente, Unidad};
use std::collections::HashSet;
use std::path::{Path, PathBuf};

pub fn nombre(m: Motor) -> &'static str {
    match m {
        Motor::Unity => "Unity",
        Motor::Godot => "Godot",
        Motor::RenPy => "Ren'Py",
        Motor::Unreal => "Unreal Engine",
        Motor::GameMaker => "GameMaker",
        Motor::RpgMaker => "RPG Maker",
        Motor::Cocos => "Cocos2d-x",
        Motor::Source => "Source",
        Motor::CryEngine => "CryEngine",
    }
}
pub fn lenguaje(m: Motor) -> &'static str {
    match m {
        Motor::Unity => "C#",
        Motor::Godot => "GDScript",
        Motor::RenPy => "Ren'Py y Python",
        Motor::Unreal => "C++ y Blueprints",
        Motor::GameMaker => "GML",
        Motor::RpgMaker => "JavaScript o Ruby",
        Motor::Cocos => "Lua, JavaScript o C++",
        Motor::Source => "C++, Squirrel y Lua",
        Motor::CryEngine => "C++ y Lua",
    }
}

/// ¿Merece la pena mirar si un archivo suelto es de un juego? Evita copiar en memoria cualquier otro.
pub fn contenedor(b: &[u8]) -> bool {
    [&b"GDPC"[..], b"RPA-", b"FORM", b"RGSSAD\0", b"\x04\x08", b"-==--==--==--==-", b"\xc1\x83\x2a\x9e", b"CCZ!", b"VBSP", b"VTF\0", b"GMAD", b"\x34\x12\xaa\x55", b"CryXmlB\0", b"CrChF", b"CryTek\0\0"].iter().any(|m| b.starts_with(m))
        || lev_juegos::unity::es(b)
        // Un PCK o un PAK llevan la firma al final, también detrás de un ejecutable.
        || b.len() > 300 && [&b"GDPC"[..], &0x5A6F12E1u32.to_le_bytes()].iter().any(|m| memchr::memmem::find(&b[b.len() - 300..], m).is_some())
}

/// Contenido de un archivo, prestado.
struct Prestado<'a>(&'a [u8]);
impl Arbol for Prestado<'_> {
    fn rutas(&self) -> &[String] { &[] }
    fn largo(&self, r: &str) -> u64 { if r.is_empty() { self.0.len() as u64 } else { 0 } }
    fn leer(&self, r: &str) -> Option<std::sync::Arc<Vec<u8>>> { r.is_empty().then(|| std::sync::Arc::new(self.0.to_vec())) }
    fn trozo(&self, r: &str, pos: u64, n: usize) -> Vec<u8> {
        usize::try_from(pos).ok().filter(|_| r.is_empty()).and_then(|i| self.0.get(i..)).map_or(vec![], |b| b[..n.min(b.len())].to_vec())
    }
}
/// ¿Es un contenedor de Unreal? Solo por lo que lleva dentro, sin mirar qué tiene al lado.
pub fn de_unreal(b: &[u8]) -> Option<Contenedor> {
    let mut c = lev_juegos::unreal::suelto::describir(&Prestado(b), "")?;
    c.entrada = Ok(PathBuf::new());
    Some(c)
}
/// Bibliotecas del motor o de .NET: su código es público y no es del juego.
fn del_motor(ruta: &str) -> bool {
    let n = ruta.rsplit('/').next().unwrap_or(ruta);
    ["UnityEngine", "Unity.", "System.", "System", "mscorlib", "netstandard", "Mono.", "Microsoft.", "GodotSharp", "nunit."].iter().any(|p| n.strip_prefix(p).is_some_and(|r| p.ends_with('.') || r.starts_with('.') || p.starts_with("Unity") || p == &"GodotSharp"))
}
/// Programas del juego que tienen su propio motor de decompilación. Los nativos son casi siempre el motor entero.
pub fn propio(ruta: &str) -> bool {
    !del_motor(ruta)
}

/// ¿Lo ha entregado ya el motor del juego? Entonces no se decompila otra vez por su cuenta.
pub fn entregado(ds: &[Deteccion], b: &[u8]) -> bool {
    let hay = |v: &[Motor]| ds.iter().any(|d| v.contains(&d.motor));
    match crate::motores::reconocer(b) {
        Some((m, _)) => match m.nombre {
            "lev-js" => hay(&[Motor::RpgMaker, Motor::Cocos]),
            "lev-lua" => hay(&[Motor::Cocos, Motor::Source, Motor::CryEngine]),
            _ => false,
        },
        None => false,
    }
}

/// Aviso para quien abre solo el ejecutable de un juego: sus recursos están en los archivos de al lado.
pub fn aviso_de_carpeta(ejecutable: &Path) -> Option<String> {
    let (m, d) = lev_juegos::junto(ejecutable)?;
    Some(format!("es el ejecutable de un juego de {}: sus guiones y recursos están aparte. Para verlos, abre la carpeta del juego: {}", nombre(m), d.display()))
}

/// Un programa nativo mayor que esto se señala, pero no se decompila junto con el juego: tardaría horas.
pub const MAX_NATIVO: u64 = 8 << 20;
/// ¿Es un programa nativo con código del propio juego? Por el sitio y el nombre que le da cada motor.
pub fn nativo_propio(ds: &[Deteccion], ruta: &str) -> bool {
    let baja = ruta.to_lowercase();
    let h = baja.rsplit('/').next().unwrap_or(&baja);
    let t = h.split('.').next().unwrap_or(h);
    let t = t.strip_prefix("lib").unwrap_or(t);
    ds.iter().any(|d| match d.motor {
        // El motor solo carga estas dos, y los sombreadores, de la carpeta de cada juego.
        Motor::Source => (matches!(t, "client" | "server") || t.starts_with("game_shader")) && baja.contains("bin/"),
        Motor::CryEngine => baja.contains("bin") && (t.starts_with("game") || t.starts_with("crygame") || t.ends_with("game")) && !["gamelauncher", "gameserver", "crygameplatform"].contains(&t),
        // Con guiones, la biblioteca es solo el motor.
        Motor::Cocos => d.variante.is_none() && matches!(t, "cocos2dcpp" | "mygame" | "game" | "hellocpp"),
        Motor::GameMaker => d.variante.is_some_and(|v| v.starts_with("YYC")) && (t == "yoyo" || h.ends_with(".exe")),
        Motor::Unreal => matches!(h, "libue4.so" | "libunreal.so") || baja.split_once("/binaries/").is_some_and(|(p, r)| {
            let p = p.rsplit('/').next().unwrap_or(p);
            r.matches('/').count() == 1 && p != "engine" && t.strip_prefix(p).is_some_and(|r| r.is_empty() || r.starts_with('-'))
        }),
        _ => false,
    })
}

/// Extrae el juego en `destino`, archivo a archivo: puede ocupar mucho más que la memoria.
pub fn extraer(a: &dyn Arbol, ds: &[Deteccion], destino: &Path, ctl: &Control) -> Result<Salida> {
    /// Texto que se entrega también al reconstructor de proyectos.
    const MAX_TEXTO: usize = 256 << 20;
    /// Recursos que entran en el grafo: un juego puede llevar cientos de miles.
    const MAX_RECURSOS: usize = 200_000;
    let mut usadas = HashSet::new();
    let (mut puestos, mut otros) = (vec![], vec![]);
    let (mut n, mut fallo, mut textos, mut total) = (0usize, None, vec![], 0usize);
    let inf = lev_juegos::extraer(a, &mut |e| {
        if fallo.is_some() || ctl.cancelar.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        let puesto;
        match escribir(destino, &e.ruta, &e.datos, &mut usadas) {
            Ok(d) => { n += 1; puesto = crate::motores::desde(&d, destino) }
            Err(x) => return fallo = Some(x),
        }
        ctl.hechas.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if [".gd", ".rpy", ".py", ".cs", ".js", ".rb", ".gml", ".blueprint.txt", ".lua", ".nut"].iter().any(|x| e.ruta.ends_with(x)) && total < MAX_TEXTO {
            if let Ok(texto) = String::from_utf8(e.datos) {
                total += texto.len();
                textos.push(ArchivoFuente { ruta: e.ruta, texto });
                puestos.push(puesto);
            }
        } else if otros.len() < MAX_RECURSOS { otros.push(puesto) }
    });
    ctl.comprobar()?;
    if let Some(e) = fallo {
        return Err(e);
    }
    let lenguaje = ds.first().map_or("", |d| lenguaje(d.motor));
    ctl.poner_pega(inf.clave);
    let mut notas = inf.notas;
    for d in ds {
        notas.extend(d.cifrado.iter().map(|c| format!("{}: {c}", nombre(d.motor))));
    }
    let mut obra = crate::motores::del_texto(textos.iter().zip(&puestos).map(|(a, r)| (&r[..], &a.texto[..])));
    for r in &otros { obra.nodo(Clase::Recurso, &format!("r@{r}"), r); }
    // El juego se conoce por sus guiones: lo demás no lleva nombres.
    let huella = crate::analisis::sha256(textos.iter().map(|a| format!("{} {}\n", a.ruta, crate::analisis::sha256(a.texto.as_bytes()))).collect::<String>().as_bytes());
    let sesion = ctl.sesion();
    let rechazos = match sesion.correcciones.gestionados.get(&huella) { Some(p) => crate::motores::renombrar(&mut textos, &puestos, &mut obra, p, destino, &mut notas)?, None => vec![] };
    let unidad = (!textos.is_empty()).then(|| Box::new(Unidad { lenguaje: lenguaje.to_lowercase(), archivos: textos, ..Default::default() }));
    Ok(Salida { lenguaje, archivos: n, notas, unidad, grafo: Some(Box::new(obra)), huella, rechazos })
}
