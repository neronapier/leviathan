//! Windows x86-64: instalador por usuario y versión portátil.
use crate::{Enlace, Obra, Pieza, Programa, ejecuta, herramientas, icono, zip};
use anyhow::{Context, Result, ensure};
use std::process::Command;

const DESTINO: &str = "x86_64-pc-windows-gnullvm";

pub fn hacer(o: &Obra) -> Result<Vec<String>> {
    let cargo = herramientas::rust(&o.trabajo, &[DESTINO])?;
    let zig = herramientas::zig(&o.trabajo)?;
    let (makensis, datos) = herramientas::nsis(&o.trabajo)?;
    let m = o.montaje("windows")?;
    std::fs::write(m.join("leviathan.ico"), icono::ico()?)?;
    std::fs::write(m.join("leviathan.manifest"), o.dato("leviathan.manifest")?)?;
    let cuatro = o.version.split('.').map(|x| x.parse::<u16>().unwrap_or(0).to_string()).chain(std::iter::repeat("0".into())).take(4).collect::<Vec<_>>().join(",");
    std::fs::write(m.join("leviathan.rc"), o.dato("leviathan.rc")?.replace("@CUATRO@", &cuatro))?;
    ejecuta(Command::new(&zig).current_dir(&m).args(["rc", "/:auto-includes", "none", "/c", "65001", "leviathan.rc", "leviathan.res"]))?;
    let extra = vec!["-C".into(), format!("link-arg={}", m.join("leviathan.res").display())];
    let b = std::fs::read(o.compila(Programa::Leviathan, &cargo, DESTINO, Enlace { zig: "x86_64-windows-gnu", extra, ..Default::default() })?)?;
    propias(&b)?;
    let ia = std::fs::read(o.compila(Programa::Ia, &cargo, DESTINO, Enlace { zig: "x86_64-windows-gnu", ..Default::default() })?)?;
    propias(&ia)?;
    let piezas = [
        // La orden `leviathan` de una consola encuentra antes el .com, que escribe en ella; el .exe es el de la ventana.
        Pieza("leviathan.com".into(), de_consola(&b)?, true),
        Pieza("leviathan.exe".into(), b, true),
        Pieza("leviathan-ia.exe".into(), ia, true),
        Pieza("LEEME.txt".into(), dos(&o.leeme("windows")?), false),
        Pieza("LICENCIAS.txt".into(), dos(&o.licencias(&cargo, DESTINO)?), false),
    ];
    let n = format!("{}-{}-windows-x86_64", o.nombre(), o.version);
    std::fs::write(o.salida.join(format!("{n}-portatil.zip")), zip(&format!("{n}/"), &piezas)?)?;
    for p in &piezas { std::fs::write(m.join(&p.0), &p.1)? }
    let kb: usize = piezas.iter().map(|p| p.1.len().div_ceil(1024)).sum();
    // NSIS solo entiende UTF-8 con su marca.
    std::fs::write(m.join("instalador.nsi"), format!("\u{feff}{}", o.dato("instalador.nsi")?.replace("@KB@", &kb.to_string()).replace("@CUATRO@", &cuatro.replace(',', "."))))?;
    let sal = o.salida.join(format!("{n}-instalador.exe"));
    ejecuta(Command::new(makensis).current_dir(&m).env("NSISDIR", datos).env("SOURCE_DATE_EPOCH", o.fecha.to_string()).args(["-V2", "-WX"]).arg(format!("-DSALIDA={}", sal.display())).arg("instalador.nsi"))?;
    Ok(vec![format!("{n}-portatil.zip"), format!("{n}-instalador.exe")])
}
fn dos(t: &str) -> Vec<u8> {
    format!("\u{feff}{}", t.replace('\n', "\r\n")).into()
}
/// Todas las bibliotecas que pide deben venir con Windows.
fn propias(b: &[u8]) -> Result<()> {
    let pe = goblin::pe::PE::parse(b)?;
    let raras: Vec<_> = pe.libraries.iter().filter(|l| { let l = l.to_lowercase(); ["libgcc", "libstdc", "libwinpthread", "libunwind", "libc++"].iter().any(|x| l.starts_with(x)) }).collect();
    ensure!(raras.is_empty(), "el programa necesita {raras:?}, que no vienen con Windows");
    Ok(())
}
/// El mismo programa marcado como de consola.
fn de_consola(b: &[u8]) -> Result<Vec<u8>> {
    let mut v = b.to_vec();
    let pe = u32::from_le_bytes(v.get(0x3c..0x40).context("PE cortado")?.try_into()?) as usize;
    let c = v.get_mut(pe + 24 + 68..pe + 24 + 70).context("PE cortado")?;
    ensure!(c == [2, 0], "el programa ya no es de ventana");
    c[0] = 3;
    Ok(v)
}
