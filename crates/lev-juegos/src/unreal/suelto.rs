//! Un .pak, un .utoc o un .ucas abierto por su cuenta: qué es, según su contenido, y desde dónde se lee.
use super::{iostore, pak};
use crate::util::*;
use crate::{Arbol, Suelto};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq)]
pub struct Contenedor {
    pub formato: String,
    pub pistas: Vec<String>,
    pub cifrado: Option<String>,
    /// El archivo por el que hay que empezar, o qué falta para poder abrirlo.
    pub entrada: Result<PathBuf, String>,
}
/// Un .pak o un .utoc por su firma; con los archivos de su lado, `a` dice también si están completos.
pub fn describir(a: &dyn Arbol, r: &str) -> Option<Contenedor> {
    let c = a.trozo(r, 0, 144);
    if iostore::es(&c) {
        let n = |i| le32(&c, i).unwrap_or(0);
        let mut pistas = vec![format!("índice de IoStore de versión {}", c.get(16)?), format!("{} trozos en {} bloques", n(24), n(28))];
        let datos = format!("{}.ucas", r.rsplit_once('.').map_or(r, |x| x.0));
        let hay = a.largo(&datos) > 0 || n(28) == 0;
        if hay { pistas.push(format!("sus datos están en {datos}")) }
        return Some(Contenedor {
            formato: "Índice de un contenedor IoStore de Unreal Engine (.utoc)".into(),
            pistas,
            cifrado: iostore::cifrado(&c).then(|| "contenedor cifrado".into()),
            entrada: if hay { Ok(r.into()) } else { Err(format!("falta a su lado {datos}, que es donde están los datos")) },
        });
    }
    let p = pak::pie(a, r)?;
    let mut pistas = vec![format!("pak de formato {}", p.version)];
    if !p.cifrado && let Some(n) = p.cuantos(a, r) { pistas.push(format!("{n} archivos")) }
    let utoc = format!("{}.utoc", r.rsplit_once('.').map_or(r, |x| x.0));
    if iostore::es(&a.trozo(&utoc, 0, 16)) { pistas.push(format!("sus paquetes están aparte, en {utoc}")) }
    Some(Contenedor { formato: "Archivo pak de Unreal Engine (.pak)".into(), pistas, cifrado: p.cifrado.then(|| "índice cifrado".into()), entrada: Ok(r.into()) })
}
/// Como `describir`, para un archivo del disco. Los .ucas no llevan firma: los reconoce que cuadren con su índice.
pub fn reconocer(ruta: &Path) -> Option<Contenedor> {
    let nombre = ruta.file_name()?.to_str()?;
    let datos = nombre.to_lowercase().ends_with(".ucas");
    let firma = |n| crate::arbol::del_disco(ruta, 0, n);
    // Listar la carpeta de cada archivo cualquiera sería lento.
    if !datos && !iostore::es(&firma(16)) {
        let n = std::fs::metadata(ruta).ok().filter(|m| m.is_file())?.len();
        let k = n.min(256);
        memchr::memmem::rfind(&crate::arbol::del_disco(ruta, n - k, k as usize), &pak::MARCA.to_le_bytes())?;
    }
    if !datos {
        let mut c = describir(&Suelto::en_disco(ruta), nombre)?;
        c.entrada = c.entrada.map(|_| ruta.into());
        return Some(c);
    }
    let tronco = &nombre[..nombre.len() - 5];
    let (tronco, parte) = tronco.rsplit_once("_s").and_then(|(t, n)| Some((t, n.parse::<u64>().ok()?))).unwrap_or((tronco, 0));
    let indice = ruta.with_file_name(format!("{tronco}.utoc"));
    let hoja = format!("{tronco}.utoc");
    let mut o = Contenedor { formato: "Datos de un contenedor IoStore de Unreal Engine (.ucas)".into(), pistas: vec![], cifrado: None, entrada: Ok(indice.clone()) };
    let falta = |t: String| Contenedor { formato: "Posibles datos de un contenedor IoStore de Unreal Engine, solo por su nombre (.ucas)".into(), entrada: Err(t), pistas: vec![], cifrado: None };
    if !indice.is_file() {
        return Some(falta(format!("falta a su lado {hoja}, que es su índice: sin él no se sabe qué contiene ni cómo está comprimido")));
    }
    let a = Suelto::en_disco(&indice);
    let x = match protegido(|| iostore::Almacen::abrir(&a, &hoja)) {
        Ok(x) => x,
        Err(e) => return Some(falta(format!("su índice, {hoja}, no se entiende: {e}"))),
    };
    let (ocupa, hay) = (x.ocupa(parte), std::fs::metadata(ruta).map_or(0, |m| m.len()));
    if hay < ocupa { return Some(falta(format!("según {hoja} debería ocupar {ocupa} bytes y ocupa {hay}: está cortado o es de otro juego"))) }
    o.pistas = vec![format!("su índice es {hoja}, de versión {}", x.version), format!("{} trozos", x.trozos.len())];
    o.cifrado = x.cifrado.then(|| "contenedor cifrado".into());
    Some(o)
}
