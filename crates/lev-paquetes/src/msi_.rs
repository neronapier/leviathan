//! Instalador de Windows: cruza las tablas con los cabinet internos para dar a cada archivo su
//! nombre y su carpeta de verdad.
use crate::{cab, util::*};
use msi::{Package, Row, Select};
use std::collections::HashMap;
use std::io::Cursor;

pub fn es(b: &[u8]) -> bool {
    // La entrada raíz del documento OLE lleva el identificador de Windows Installer.
    const CLSID: [u8; 16] = [0x84, 0x10, 0x0c, 0, 0, 0, 0, 0, 0xc0, 0, 0, 0, 0, 0, 0, 0x46];
    let raiz = || -> Res<usize> {
        let bits = le16(b, 30)?;
        if !(7..=16).contains(&bits) {
            return Err("sector inválido".into());
        }
        us((le32(b, 48)? as u64 + 1) << bits)
    };
    b.starts_with(&[0xd0, 0xcf, 0x11, 0xe0, 0xa1, 0xb1, 0x1a, 0xe1]) && raiz().and_then(|r| Ok(tramo(b, r + 80, 16)? == CLSID)) == Ok(true)
}

fn texto(f: &Row, col: &str) -> String {
    if !f.has_column(col) {
        return String::new();
    }
    f[col].as_str().unwrap_or_default().to_string()
}
/// «corto|largo» → largo.
fn largo(n: &str) -> &str {
    n.rsplit('|').next().unwrap_or(n)
}

fn filas(p: &mut Package<Cursor<&[u8]>>, tabla: &str, cols: &[&str]) -> Res<Vec<Vec<String>>> {
    if !p.has_table(tabla) {
        return Ok(vec![]);
    }
    let r = p.select_rows(Select::table(tabla)).map_err(|e| format!("tabla {tabla} dañada: {e}"))?;
    Ok(r.map(|f| cols.iter().map(|c| texto(&f, c)).collect()).collect())
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let mut p = Package::open(Cursor::new(b)).map_err(|e| format!("base de datos dañada: {e}"))?;
    let carpetas: HashMap<String, (String, String)> = filas(&mut p, "Directory", &["Directory", "Directory_Parent", "DefaultDir"])?
        .into_iter()
        .map(|mut v| {
            // «destino:origen»; un punto significa «la misma que la superior».
            let d = largo(v[2].split(':').next().unwrap_or_default()).to_string();
            (std::mem::take(&mut v[0]), (std::mem::take(&mut v[1]), d))
        })
        .collect();
    let ruta_de = |id: &str| {
        let (mut v, mut id) = (vec![], id.to_string());
        for _ in 0..50 {
            let Some((padre, d)) = carpetas.get(&id) else { break };
            if padre.is_empty() || *padre == id {
                break;
            }
            if d != "." {
                v.push(d.clone());
            }
            id = padre.clone();
        }
        v.reverse();
        v.join("/")
    };
    let componentes: HashMap<String, String> =
        filas(&mut p, "Component", &["Component", "Directory_"])?.into_iter().map(|v| (v[0].clone(), ruta_de(&v[1]))).collect();
    let archivos: HashMap<String, String> = filas(&mut p, "File", &["File", "Component_", "FileName"])?
        .into_iter()
        .map(|v| {
            let c = componentes.get(&v[1]).map(String::as_str).unwrap_or_default();
            (v[0].clone(), format!("{c}/{}", largo(&v[2])))
        })
        .collect();
    let mut faltan: std::collections::BTreeSet<&String> = archivos.keys().collect();
    for c in filas(&mut p, "Media", &["Cabinet"])? {
        match c[0].strip_prefix('#') {
            None if c[0].is_empty() => s.aviso("los archivos van sueltos junto al MSI, no dentro"),
            None => s.aviso(format!("el cabinet {} es un archivo aparte", c[0])),
            Some(n) => {
                let r = p.read_stream(n).map_err(|e| e.to_string()).and_then(|f| leer_max(f, b.len()));
                let r = r.and_then(|d| cab::leer(&d, s.queda()));
                match r {
                    Ok(v) => {
                        for (clave, d) in v {
                            faltan.remove(&clave);
                            s.intentar(archivos.get(&clave).unwrap_or(&clave), d)?;
                        }
                    }
                    Err(e) if e == TOPE => return Err(e),
                    Err(e) => s.aviso(format!("cabinet {n}: {e}")),
                }
            }
        }
    }
    if !faltan.is_empty() {
        s.aviso(format!("{} archivos del instalador no están en sus cabinet", faltan.len()));
    }
    // Las acciones personalizadas llevan aquí sus DLL y guiones.
    let sueltos: Vec<String> = p.streams().filter(|n| n.starts_with("Binary.") || n.starts_with("Icon.")).collect();
    for n in sueltos {
        let d = p.read_stream(&n).map_err(|e| e.to_string()).and_then(|f| leer_max(f, s.queda().min(b.len())));
        s.intentar(&n.replacen('.', "/", 1), d)?;
    }
    Ok(())
}
