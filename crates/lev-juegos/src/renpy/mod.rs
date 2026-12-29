//! Juegos hechos con Ren'Py: archivos .rpa y guiones .rpyc.
pub mod guion;
pub mod pickle;

use crate::util::*;
use crate::{Arbol, Extraido, Informe};
use pickle::{Pickle, Val};
use rayon::prelude::*;

pub struct Entrada {
    pub ruta: String,
    /// Bytes que van delante del contenido y no están en el cuerpo del archivo.
    pub previo: Vec<u8>,
    pub trozos: Vec<(u64, u64)>,
}
fn hexa(t: Option<&str>) -> Res<u64> {
    t.and_then(|t| u64::from_str_radix(t.trim(), 16).ok()).ok_or("cabecera de RPA no válida".into())
}
/// Índice de un archivo RPA 2.0 o 3.0. La clave de la 3.0 está escrita en su propia cabecera.
pub fn indice(leer: &dyn Fn(u64, usize) -> Vec<u8>, total: u64) -> Res<Vec<Entrada>> {
    let c = leer(0, 64);
    let fin = memchr::memchr(b'\n', &c).unwrap_or(c.len());
    let linea = String::from_utf8_lossy(&c[..fin]).into_owned();
    let mut p = linea.split(' ');
    let (pos, clave) = match p.next() {
        Some("RPA-2.0") => (hexa(p.next())?, 0),
        Some("RPA-3.0") => {
            let pos = hexa(p.next())?;
            let mut k = 0;
            for x in p.filter(|x| !x.is_empty()) {
                k ^= hexa(Some(x))?;
            }
            (pos, k)
        }
        _ => return Err("cabecera de RPA propia del juego (posible protección): no se abre".into()),
    };
    let resto = total.checked_sub(pos).ok_or("índice fuera del archivo")?;
    let d = leer_max(flate2::read::ZlibDecoder::new(&leer(pos, resto.min(256 << 20) as usize)[..]), 512 << 20)?;
    let p = Pickle::leer(&d)?;
    let mut v = vec![];
    for (k, x) in p.mapa(p.raiz) {
        let ruta = match &p.v[*k] {
            Val::Texto(t) => t.clone(),
            Val::Bytes(b) => String::from_utf8_lossy(b).into_owned(),
            _ => return Err("nombre no válido en el índice".into()),
        };
        let mut e = Entrada { ruta, previo: vec![], trozos: vec![] };
        for t in p.lista(*x) {
            let t = p.lista(*t);
            let n = |k: usize| t.get(k).and_then(|x| p.entero(*x)).map(|x| x as u64 ^ clave).ok_or("entrada no válida en el índice");
            let (pos, mut largo) = (n(0)?, n(1)?);
            if let Some(b) = t.get(2) {
                let b = match &p.v[*b] {
                    Val::Texto(t) => t.as_bytes(),
                    Val::Bytes(b) => b,
                    _ => &[],
                };
                largo = largo.checked_sub(b.len() as u64).ok_or("entrada no válida en el índice")?;
                e.previo.extend(b);
            }
            if pos.checked_add(largo).is_none_or(|f| f > total) {
                return Err(format!("{} se sale del archivo", e.ruta));
            }
            e.trozos.push((pos, largo));
        }
        v.push(e);
    }
    v.sort_by_key(|e| e.trozos.first().copied());
    Ok(v)
}
fn guion(ruta: &str, d: &[u8]) -> Option<(String, Res<guion::Fuente>)> {
    let r = ruta.to_lowercase();
    if !(r.ends_with(".rpyc") || r.ends_with(".rpymc")) {
        return None;
    }
    Some((ruta[..ruta.len() - 1].into(), protegido(|| guion::fuente(d))))
}
pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let suelto: Vec<&String> = a.rutas().iter().filter(|r| r.ends_with(".rpyc") || r.ends_with(".rpymc")).collect();
    let abierto = |inf: &mut Informe, base: &str, g: Option<(String, Res<guion::Fuente>)>| match g? {
        (n, Ok(f)) => {
            for x in f.notas {
                inf.nota(format!("{base}{n}: {x}"));
            }
            Some(Extraido { ruta: format!("{base}{n}"), datos: f.texto.into_bytes() })
        }
        (n, Err(e)) => {
            inf.nota(format!("{base}{n}c: {e}"));
            None
        }
    };
    for t in suelto.chunks(64) {
        let v: Vec<_> = t.par_iter().map(|r| guion(&ruta_segura(r), a.leer(r).as_deref().map_or(&[], |v| v))).collect();
        for g in v {
            abierto(inf, "", g).into_iter().for_each(&mut *salida);
        }
    }
    for r in a.rutas().iter().filter(|r| r.to_lowercase().ends_with(".rpa")) {
        let total = a.largo(r);
        let v = match indice(&|i, n| a.trozo(r, i, n), total) {
            Ok(v) => v,
            Err(e) => {
                inf.nota(format!("{r}: {e}"));
                continue;
            }
        };
        let base = format!("{}/", ruta_segura(r));
        for t in v.chunks(64) {
            let hecho: Vec<_> = t.par_iter().map(|e| {
                let mut d = e.previo.clone();
                for (i, n) in &e.trozos {
                    if d.len() as u64 + n > TOPE as u64 {
                        return (ruta_segura(&e.ruta), Err("archivo demasiado grande".to_string()), None);
                    }
                    d.extend(a.trozo(r, *i, *n as usize));
                }
                let n = ruta_segura(&e.ruta);
                let g = guion(&n, &d);
                (n, Ok(d), g)
            }).collect();
            for (n, d, g) in hecho {
                match d {
                    Ok(d) => {
                        abierto(inf, &base, g).into_iter().for_each(&mut *salida);
                        salida(Extraido { ruta: format!("{base}{n}"), datos: d });
                    }
                    Err(e) => inf.nota(format!("{base}{n}: {e}")),
                }
            }
        }
    }
}
