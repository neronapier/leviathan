//! macOS: un `.app` por procesador. Solo en un Mac: enlazar pide las bibliotecas de Apple, y su licencia las limita a sus equipos.
use crate::{Enlace, Obra, Pieza, Programa, herramientas, icono, zip};
use anyhow::{Result, ensure};

/// La primera versión de macOS para cada procesador que admite Rust.
const DESTINOS: [(&str, &str, &str); 2] = [("x86_64-apple-darwin", "x86_64", "10.12"), ("aarch64-apple-darwin", "arm64", "11.0")];

pub fn hacer(o: &Obra) -> Result<Vec<String>> {
    ensure!(cfg!(target_os = "macos"), "El .app se genera en un Mac con las herramientas de línea de órdenes de Apple");
    let cargo = herramientas::rust(&o.trabajo, &DESTINOS.map(|d| d.0))?;
    let mut hechos = Vec::new();
    for (destino, arq, minima) in DESTINOS {
        let hace = |que| -> Result<Vec<u8>> { Ok(std::fs::read(o.compila(que, &cargo, destino, Enlace { entorno: vec![("MACOSX_DEPLOYMENT_TARGET", minima.into())], ..Default::default() })?)?) };
        let (b, ia) = (hace(Programa::Leviathan)?, hace(Programa::Ia)?);
        let n = format!("{}-{}-macos-{arq}.zip", o.nombre(), o.version);
        let mut p = app(o, b, ia, minima)?;
        p.push(Pieza("LEEME.txt".into(), o.leeme("mac")?.into(), false));
        p.push(Pieza("LICENCIAS.txt".into(), o.licencias(&cargo, destino)?.into(), false));
        std::fs::write(o.salida.join(&n), zip(&format!("leviathan-{}/", o.version), &p)?)?;
        hechos.push(n);
    }
    Ok(hechos)
}
fn app(o: &Obra, b: Vec<u8>, ia: Vec<u8>, minima: &str) -> Result<Vec<Pieza>> {
    let c = "Leviathan.app/Contents";
    Ok(vec![
        Pieza(format!("{c}/Info.plist"), o.dato("Info.plist")?.replace("@MINIMA@", minima).into(), false),
        Pieza(format!("{c}/PkgInfo"), b"APPL????".to_vec(), false),
        Pieza(format!("{c}/MacOS/leviathan"), b, true),
        Pieza(format!("{c}/MacOS/leviathan-ia"), ia, true),
        Pieza(format!("{c}/Resources/leviathan.icns"), icono::icns()?, false),
    ])
}
