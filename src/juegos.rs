//! Juegos: su motor guarda el código y los recursos en contenedores propios, repartidos en varios archivos.
use crate::analisis::Control;
use crate::motores::{escribir, Salida};
use anyhow::Result;
use lev_juegos::{Arbol, Deteccion, Motor};
use lev_proyecto::material::{ArchivoFuente, Unidad};
use std::collections::HashSet;
use std::path::Path;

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
    [&b"GDPC"[..], b"RPA-", b"UnityFS\0", b"UnityWeb\0", b"UnityRaw\0", b"FORM", b"RGSSAD\0", b"\x04\x08", b"-==--==--==--==-", b"\xc1\x83\x2a\x9e", b"CCZ!", b"VBSP", b"VTF\0", b"GMAD", b"\x34\x12\xaa\x55", b"CryXmlB\0", b"CrChF", b"CryTek\0\0"].iter().any(|m| b.starts_with(m))
        // Un PCK o un PAK llevan la firma al final, también detrás de un ejecutable.
        || b.len() > 300 && [&b"GDPC"[..], &0x5A6F12E1u32.to_le_bytes()].iter().any(|m| memchr::memmem::find(&b[b.len() - 300..], m).is_some())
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
pub fn entregado(ms: &[Motor], b: &[u8]) -> bool {
    match crate::motores::reconocer(b) {
        Some((m, _)) => match m.nombre {
            "lev-js" => ms.iter().any(|m| matches!(m, Motor::RpgMaker | Motor::Cocos)),
            "lev-lua" => ms.iter().any(|m| matches!(m, Motor::Cocos | Motor::Source | Motor::CryEngine)),
            _ => false,
        },
        None => false,
    }
}

/// Extrae el juego en `destino`, archivo a archivo: puede ocupar mucho más que la memoria.
pub fn extraer(a: &dyn Arbol, ds: &[Deteccion], destino: &Path, ctl: &Control) -> Result<Salida> {
    /// Texto que se entrega también al reconstructor de proyectos.
    const MAX_TEXTO: usize = 256 << 20;
    let mut usadas = HashSet::new();
    let (mut n, mut fallo, mut textos, mut total) = (0usize, None, vec![], 0usize);
    let inf = lev_juegos::extraer(a, &mut |e| {
        if fallo.is_some() || ctl.cancelar.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        match escribir(destino, &e.ruta, &e.datos, &mut usadas) {
            Ok(_) => n += 1,
            Err(x) => return fallo = Some(x),
        }
        ctl.hechas.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if [".gd", ".rpy", ".py", ".cs", ".js", ".rb", ".gml", ".blueprint.txt", ".lua", ".nut"].iter().any(|x| e.ruta.ends_with(x)) && total < MAX_TEXTO {
            if let Ok(texto) = String::from_utf8(e.datos) {
                total += texto.len();
                textos.push(ArchivoFuente { ruta: e.ruta, texto });
            }
        }
    });
    ctl.comprobar()?;
    if let Some(e) = fallo {
        return Err(e);
    }
    let lenguaje = ds.first().map_or("", |d| lenguaje(d.motor));
    let mut notas = inf.notas;
    for d in ds {
        notas.extend(d.cifrado.iter().map(|c| format!("{}: {c}", nombre(d.motor))));
    }
    let unidad = (!textos.is_empty()).then(|| Box::new(Unidad { lenguaje: lenguaje.to_lowercase(), archivos: textos, ..Default::default() }));
    Ok(Salida { lenguaje, archivos: n, notas, unidad })
}
