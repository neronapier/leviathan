//! Qué motor hizo el juego, deducido de sus archivos y no de sus nombres solamente.
use crate::util::*;
use std::collections::BTreeMap;
use crate::{Arbol, cocos, cry, gamemaker, godot, rpgmaker, source, unity, unreal};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Motor {
    Unity,
    Godot,
    RenPy,
    Unreal,
    GameMaker,
    RpgMaker,
    Cocos,
    Source,
    CryEngine,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Deteccion {
    pub motor: Motor,
    /// Vacía si ningún archivo la dice.
    pub version: String,
    /// En Unity y GameMaker, cómo está compilado el código del juego.
    pub variante: Option<&'static str>,
    /// Lo que se vio y en qué archivo, de más a menos concluyente.
    pub evidencias: Vec<String>,
    /// Partes cifradas o protegidas: se dicen y no se abren.
    pub cifrado: Vec<String>,
}
fn hoja(r: &str) -> &str {
    r.rsplit('/').next().unwrap_or(r)
}
#[derive(Default)]
struct Pista {
    version: String,
    variante: Option<&'static str>,
    firmes: Vec<String>,
    debiles: Vec<String>,
    cifrado: Vec<String>,
}
impl Pista {
    fn firme(&mut self, t: String) {
        self.firmes.push(t);
    }
    fn version(&mut self, t: impl Into<String>) {
        if self.version.is_empty() {
            self.version = t.into();
        }
    }
}
/// Texto entre `a` y la siguiente comilla.
fn entre(t: &str, a: &str) -> Option<String> {
    let r = &t[t.find(a)? + a.len()..];
    Some(r[..r.find(['"', '\''])?].to_string()).filter(|v| v.len() < 40)
}

/// Motores reconocidos. Hace falta al menos una prueba en el contenido: el nombre de un archivo no basta.
pub fn detectar(a: &dyn Arbol) -> Vec<Deteccion> {
    use Motor::*;
    let mut p: BTreeMap<Motor, Pista> = Default::default();
    let mut ensamblados = false;
    let mut con_cry = None;
    for r in a.rutas() {
        let c = a.trozo(r, 0, 96);
        let h = hoja(r).to_lowercase();
        let firme = |p: &mut BTreeMap<Motor, Pista>, m: Motor, t: &str| p.entry(m).or_default().firme(format!("{t} ({r})"));
        // Unity.
        if unity::paquete::es(&c) {
            firme(&mut p, Unity, "paquete de recursos de Unity");
        } else if unity::parece_serie(&c, a.largo(r)) {
            firme(&mut p, Unity, "archivo de objetos serializados de Unity");
            let pos = if u32::from_be_bytes([c[8], c[9], c[10], c[11]]) >= 22 { 48 } else { 20 };
            let v: String = c[pos.min(c.len())..].iter().take_while(|b| b.is_ascii_graphic()).map(|b| *b as char).collect();
            // Los recursos incluidos con el motor pueden ser de una revisión anterior: manda el del juego.
            let u = p.entry(Unity).or_default();
            if matches!(&*h, "globalgamemanagers" | "maindata" | "level0") && !v.is_empty() {
                u.version.clone_from(&v);
            }
            u.version(v);
        } else if h == "global-metadata.dat" {
            let u = p.entry(Unity).or_default();
            u.variante = Some("IL2CPP");
            if unity::il2cpp::es(&c) {
                u.firme(format!("metadatos de IL2CPP ({r})"));
            } else {
                u.debiles.push(format!("archivo de metadatos sin su marca ({r})"));
                u.cifrado.push(format!("{r}: metadatos de IL2CPP cifrados o alterados"));
            }
        } else if matches!(&*h, "unityplayer.dll" | "unityplayer.so" | "libunity.so" | "unityplayer.dylib") {
            p.entry(Unity).or_default().debiles.push(format!("biblioteca del motor ({r})"));
        } else if h.ends_with(".dll") && r.contains("Managed/") && c.starts_with(b"MZ") {
            ensamblados = true;
        }
        // Godot.
        if let Some(i) = godot::localizar(a, r) {
            firme(&mut p, Godot, if i == 0 { "paquete PCK" } else { "paquete PCK dentro del ejecutable" });
            let g = p.entry(Godot).or_default();
            match godot::indice(&|i, n| a.trozo(r, i, n), i, a.largo(r)) {
                Ok(x) => {
                    g.version(format!("{}.{}.{}", x.version.0, x.version.1, x.version.2));
                    let n = x.entradas.iter().filter(|e| e.cifrada).count();
                    if x.cifrado {
                        g.cifrado.push(format!("{r}: índice del paquete cifrado"));
                    } else if n > 0 {
                        g.cifrado.push(format!("{r}: {n} archivos cifrados"));
                    }
                }
                Err(e) => g.debiles.push(format!("{r}: {e}")),
            }
        }
        if h == "project.binary" && c.starts_with(b"ECFG") {
            firme(&mut p, Godot, "proyecto exportado sin empaquetar");
        } else if h.ends_with(".gdc") && c.starts_with(b"GDSC") {
            firme(&mut p, Godot, "guion compilado de Godot");
        }
        // Ren'Py.
        if c.starts_with(b"RENPY RPC2") {
            firme(&mut p, RenPy, "guion compilado");
        } else if c.starts_with(b"RPA-") {
            firme(&mut p, RenPy, "archivo RPA");
        } else if h == "script_version.txt" && c.starts_with(b"(") {
            let v = String::from_utf8_lossy(&c).trim().trim_matches(['(', ')']).replace(", ", ".");
            let g = p.entry(RenPy).or_default();
            g.version(v);
            g.debiles.push(format!("versión del guion ({r})"));
        } else if h.ends_with(".rpa") {
            p.entry(RenPy).or_default().cifrado.push(format!("{r}: cabecera propia del juego, posible protección"));
        }
        // Unreal.
        if h.ends_with(".pak") && let Some(x) = unreal::pie(a, r) {
            firme(&mut p, Unreal, &format!("archivo pak de formato {}", x.version));
            if x.version < 10 {
                p.entry(Unreal).or_default().version("4");
            }
            if x.cifrado {
                p.entry(Unreal).or_default().cifrado.push(format!("{r}: índice cifrado"));
            }
        } else if c.starts_with(b"-==--==--==--==-") {
            firme(&mut p, Unreal, "contenedor IoStore");
            let u = p.entry(Unreal).or_default();
            // Unreal 4.25 a 4.27 llegaron a la versión 3 de este índice.
            u.version(if c.get(16).is_some_and(|v| *v > 3) { "5" } else { "4" });
            if c.get(80).is_some_and(|m| m & 2 != 0) {
                u.cifrado.push(format!("{r}: contenedor cifrado"));
            }
        } else if c.starts_with(&[0xc1, 0x83, 0x2a, 0x9e]) {
            firme(&mut p, Unreal, "paquete de Unreal");
            let v = u32::from_le_bytes([c[4], c[5], c[6], c[7]]) as i32;
            p.entry(Unreal).or_default().version(if v <= -8 { "5" } else { "4" });
        }
        // GameMaker.
        if gamemaker::es(&c) && let Ok(x) = gamemaker::general(a, r) {
            firme(&mut p, GameMaker, &format!("datos del juego, código de formato {}", x.codigo));
            let g = p.entry(GameMaker).or_default();
            g.version(x.version);
            g.variante = Some(if x.nativo { "YYC (código nativo)" } else { "código intermedio" });
        }
        // Cocos.
        if cocos::ccz(&c) {
            firme(&mut p, Cocos, "textura de Cocos2d");
        } else if (h.starts_with("settings") && h.contains(".js") || h == "project.json") && let Some(b) = a.leer(r) && let Some((x, v)) = cocos::configuracion(&h, &b) {
            firme(&mut p, Cocos, "configuración del juego");
            let g = p.entry(Cocos).or_default();
            g.variante = Some(x);
            g.version(v);
        } else if (h.contains("cocos") || matches!(&*h, "libgame.so" | "libmygame.so" | "libhellocpp.so")) && (c.starts_with(b"\x7fELF") || c.starts_with(b"MZ")) && let Some(v) = a.leer(r).and_then(|b| cocos::biblioteca(&b)) {
            firme(&mut p, Cocos, "biblioteca de Cocos2d-x");
            p.entry(Cocos).or_default().version(v);
        }
        // Source.
        if let Some(f) = source::formato(&c) {
            firme(&mut p, Source, &f.split(": ").next().unwrap_or(&f).to_lowercase());
        } else if h == "gameinfo.txt" && let Some(t) = a.leer(r).and_then(|b| source::ficha(&b)) {
            firme(&mut p, Source, &format!("ficha del juego: {}", t.chars().take(60).collect::<String>()));
            p.entry(Source).or_default().version("1");
        } else if h == "gameinfo.gi" && a.leer(r).is_some_and(|b| source::ficha(&b).is_some()) {
            firme(&mut p, Source, "ficha del juego");
            p.entry(Source).or_default().version("2");
        }
        // CryEngine.
        if let Some(f) = cry::formato(&c) {
            firme(&mut p, CryEngine, f);
        } else if h.ends_with(".cryproject") && let Some(v) = a.leer(r).and_then(|b| cry::proyecto(&b)) {
            firme(&mut p, CryEngine, "proyecto");
            p.entry(CryEngine).or_default().version(v);
        } else if h.ends_with(".pak") && c.starts_with(b"PK") && *con_cry.get_or_insert_with(|| cry::con_motor(a)) {
            firme(&mut p, CryEngine, "archivo pak junto al motor");
        }
        // RPG Maker.
        if c.starts_with(b"RGSSAD\0") {
            firme(&mut p, RpgMaker, "archivo RGSSAD");
            let g = p.entry(RpgMaker).or_default();
            g.version(match (c.get(7), h.rsplit('.').next()) { (Some(3), _) => "VX Ace", (_, Some("rgss2a")) => "VX", _ => "XP" });
            g.cifrado.push(format!("{r}: archivo cifrado por el motor"));
        } else if c.get(1..12) == Some(b"LcfDataBase") {
            firme(&mut p, RpgMaker, "base de datos de RPG Maker 2000 o 2003");
        } else if c.starts_with(b"RPGMV\0") {
            firme(&mut p, RpgMaker, "recurso cifrado de RPG Maker MV o MZ");
            let g = p.entry(RpgMaker).or_default();
            if g.cifrado.is_empty() {
                g.cifrado.push("imágenes o sonidos cifrados por el motor (cabecera RPGMV)".into());
            }
        } else if matches!(&*h, "rpg_core.js" | "rmmz_core.js") {
            let t = a.leer(r).map(|b| String::from_utf8_lossy(&b[..b.len().min(1 << 20)]).into_owned()).unwrap_or_default();
            if let Some(v) = entre(&t, "RPGMAKER_VERSION = \"").or(entre(&t, "RPGMAKER_VERSION = '")) {
                firme(&mut p, RpgMaker, "núcleo del motor");
                p.entry(RpgMaker).or_default().version(format!("{} {v}", if h.starts_with("rpg") { "MV" } else { "MZ" }));
            }
        } else if rpgmaker::marshal::es(&c) && let Some(v) = rpgmaker::de_ruby(&h) {
            firme(&mut p, RpgMaker, "datos serializados de Ruby");
            p.entry(RpgMaker).or_default().version(v);
        }
    }
    if let Some(u) = p.get_mut(&Unity) && u.variante.is_none() && ensamblados {
        u.variante = Some("Mono");
    }
    p.into_iter().filter(|x| !x.1.firmes.is_empty()).map(|(motor, x)| {
        let n = x.firmes.len();
        let mut e: Vec<String> = x.firmes.into_iter().take(8).collect();
        if n > 8 {
            e.push(format!("y {} archivos más del mismo motor", n - 8));
        }
        e.extend(x.debiles.into_iter().take(8));
        Deteccion { motor, version: x.version, variante: x.variante, evidencias: e, cifrado: x.cifrado }
    }).collect()
}
/// Parte de un archivo, con un tope razonable.
pub(crate) fn parte(a: &dyn Arbol, r: &str, i: u64, n: u64) -> Res<Vec<u8>> {
    if n > TOPE as u64 || i.checked_add(n).is_none_or(|f| f > a.largo(r)) {
        return Err("fuera del archivo".into());
    }
    let v = a.trozo(r, i, n as usize);
    if v.len() as u64 == n { Ok(v) } else { Err("no se pudo leer".into()) }
}
