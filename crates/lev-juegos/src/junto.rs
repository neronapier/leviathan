//! ¿Es un ejecutable suelto el arranque de un juego? Lo dice lo que tiene al lado, comprobado por su contenido.
use crate::{Arbol, Motor, detectar};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Unos pocos archivos del disco elegidos por su sitio.
struct Pocos {
    raiz: PathBuf,
    rutas: Vec<String>,
}
impl Arbol for Pocos {
    fn rutas(&self) -> &[String] { &self.rutas }
    fn largo(&self, r: &str) -> u64 { std::fs::metadata(self.raiz.join(r)).map_or(0, |m| m.len()) }
    fn leer(&self, r: &str) -> Option<Arc<Vec<u8>>> {
        // Aquí solo se miran fichas de texto y bibliotecas, nunca los recursos.
        if self.largo(r) > 32 << 20 { return None }
        std::fs::read(self.raiz.join(r)).ok().map(Arc::new)
    }
    fn trozo(&self, r: &str, pos: u64, n: usize) -> Vec<u8> { crate::arbol::del_disco(&self.raiz.join(r), pos, n) }
}
/// Lo que hay en una carpeta, sin entrar en ella: archivos y subcarpetas.
fn listar(d: &Path) -> (Vec<String>, Vec<String>) {
    let (mut a, mut c) = (vec![], vec![]);
    for e in std::fs::read_dir(d).into_iter().flatten().flatten().take(20_000) {
        let (Ok(t), Some(n)) = (e.file_type(), e.file_name().to_str().map(String::from)) else { continue };
        if t.is_dir() { c.push(n) } else if t.is_file() { a.push(n) }
    }
    a.sort();
    c.sort();
    (a, c)
}
/// Carpetas en las que varios motores guardan el ejecutable, por debajo de la del juego.
fn de_programas(n: &str) -> bool {
    let n = n.to_lowercase();
    matches!(&*n, "bin" | "bin32" | "bin64" | "binaries" | "win32" | "win64" | "linux" | "linux32" | "linux64" | "win_x64" | "win_x86" | "linux_x64" | "x64" | "x86" | "lib")
        || ["py2-", "py3-", "windows-", "linux-"].iter().any(|p| n.starts_with(p))
}

/// Motor del juego al que pertenece el ejecutable y carpeta que hay que abrir para verlo entero.
pub fn junto(ejecutable: &Path) -> Option<(Motor, PathBuf)> {
    let ruta = ejecutable.canonicalize().ok()?;
    let nombre = ruta.file_name()?.to_str()?.to_string();
    let tronco = ruta.file_stem()?.to_str()?.to_string();
    let mut raiz = ruta.parent()?.to_path_buf();
    // En macOS los datos no están junto al ejecutable, sino en la carpeta de recursos del programa.
    if raiz.ends_with("Contents/MacOS") {
        let app = raiz.parent()?.parent()?;
        let r = raiz.parent()?.join("Resources");
        let mut v: Vec<String> = ["globalgamemanagers", "mainData", "data.unity3d"].iter().map(|x| format!("Data/{x}")).collect();
        v.extend(listar(&r).0.into_iter().filter(|x| x.ends_with(".pck")));
        v.extend(["game.ios".into(), "autorun/game/script_version.txt".into()]);
        v.extend(listar(&r.join("autorun/game")).0.into_iter().filter(|x| x.ends_with(".rpa") || x.ends_with(".rpyc")).take(20).map(|x| format!("autorun/game/{x}")));
        return motor(r, v).map(|m| (m, app.into()));
    }
    let del_motor = ["unityplayer.", "gameassembly."].iter().any(|p| nombre.to_lowercase().starts_with(p));
    let mut debajo = String::new();
    for nivel in 0..4 {
        let (archivos, carpetas) = listar(&raiz);
        let mut v: Vec<String> = vec![];
        let con = |c: &str, exts: &[&str]| -> Vec<String> {
            listar(&raiz.join(c)).0.into_iter().filter(|x| exts.iter().any(|e| x.to_lowercase().ends_with(e))).take(20).map(|x| format!("{c}/{x}")).collect()
        };
        if nivel == 0 {
            for c in carpetas.iter().filter(|c| c.strip_suffix("_Data").is_some_and(|n| del_motor || n == nombre || n == tronco)) {
                v.extend(["globalgamemanagers", "mainData", "data.unity3d", "level0"].iter().map(|x| format!("{c}/{x}")));
            }
            v.extend(archivos.iter().filter(|x| {
                let x = x.to_lowercase();
                x.strip_suffix(".pck").is_some_and(|n| n == nombre.to_lowercase() || n == tronco.to_lowercase())
                    || matches!(&*x, "data.win" | "game.unx" | "game.rgssad" | "game.rgss2a" | "game.rgss3a" | "rpg_rt.ldb" | "libcocos2d.dll")
            }).cloned());
            v.extend(["assets/game.unx", "assets/data.win", "www/js/rpg_core.js", "js/rpg_core.js", "js/rmmz_core.js", "Data/System.rxdata", "Data/System.rvdata", "Data/System.rvdata2"].map(String::from));
        }
        if carpetas.iter().any(|c| c == "renpy") {
            v.push("game/script_version.txt".into());
            v.extend(con("game", &[".rpa", ".rpyc"]));
        }
        for c in &carpetas {
            // En Unreal, la carpeta del juego está al lado de su lanzador o es la que contiene «Binaries».
            if nivel == 0 || *c == debajo { v.extend(con(&format!("{c}/Content/Paks"), &[".pak", ".utoc"])); }
            v.extend(["gameinfo.txt", "gameinfo.gi"].iter().map(|x| format!("{c}/{x}")));
        }
        v.extend(archivos.iter().filter(|x| x.ends_with(".cryproject")).cloned());
        if let Some(m) = motor(raiz.clone(), v) { return Some((m, raiz)) }
        let aqui = raiz.file_name()?.to_str()?.to_string();
        // «Juego/Binaries/Win64»: se sube también por la carpeta que contiene «Binaries».
        if !de_programas(&aqui) && !debajo.eq_ignore_ascii_case("binaries") { return None }
        debajo = aqui;
        raiz.pop();
    }
    None
}
fn motor(raiz: PathBuf, mut rutas: Vec<String>) -> Option<Motor> {
    rutas.retain(|r| raiz.join(r).is_file());
    detectar(&Pocos { raiz, rutas }).first().map(|d| d.motor)
}
