//! APFS, sin cifrar. Se lee el punto de control más reciente.
use crate::{hfs, util::*};
use std::collections::{HashMap, HashSet};

pub fn es(b: &[u8]) -> bool {
    b.get(32..36) == Some(b"NXSB")
}

/// Suma de Fletcher de 64 bits que protege cada objeto.
fn suma_valida(o: &[u8]) -> bool {
    let (mut a, mut c) = (0u64, 0u64);
    for w in o[8..].chunks_exact(4) {
        a = (a + u32::from_le_bytes([w[0], w[1], w[2], w[3]]) as u64) % 0xffff_ffff;
        c = (c + a) % 0xffff_ffff;
    }
    let x = 0xffff_ffff - (a + c) % 0xffff_ffff;
    let y = 0xffff_ffff - (a + x) % 0xffff_ffff;
    le64(o, 0) == Ok(y << 32 | x)
}

struct Disco<'a> {
    b: &'a [u8],
    bloque: usize,
}
type Registro<'a> = (&'a [u8], &'a [u8]);
type Mapa = HashMap<u64, (u64, u64)>;

impl<'a> Disco<'a> {
    fn objeto(&self, n: u64) -> Res<&'a [u8]> {
        let o = tramo(self.b, us(n)?.checked_mul(self.bloque).ok_or("bloque imposible")?, self.bloque)?;
        if suma_valida(o) { Ok(o) } else { Err(format!("bloque {n} dañado")) }
    }
    /// Todos los registros de las hojas de un árbol B. `mapa` traduce los identificadores virtuales.
    fn arbol(&self, raiz: u64, mapa: Option<&Mapa>, avisos: &mut Vec<String>) -> Res<Vec<Registro<'a>>> {
        let (mut v, mut pila, mut vistos) = (vec![], vec![raiz], HashSet::new());
        while let Some(n) = pila.pop() {
            if !vistos.insert(n) {
                return Err("árbol con ciclos".into());
            }
            let r = (|| {
                let n = match mapa {
                    Some(m) => m.get(&n).ok_or("objeto que no está en el mapa")?.1,
                    None => n,
                };
                self.nodo(self.objeto(n)?)
            })();
            match r {
                Err(e) if n == raiz => return Err(e),
                Err(e) => avisos.push(format!("parte del índice es ilegible: {e}")),
                Ok((true, r)) => v.extend(r),
                Ok((false, r)) => {
                    for (_, d) in r.iter().rev() {
                        pila.push(le64(d, 0)?);
                    }
                }
            }
        }
        Ok(v)
    }
    fn nodo(&self, o: &'a [u8]) -> Res<(bool, Vec<Registro<'a>>)> {
        let (marcas, n) = (le16(o, 32)?, lu(o, 36)?);
        let (hoja, fijo) = (marcas & 2 != 0, marcas & 4 != 0);
        let toc = 56 + le16(o, 40)? as usize;
        let claves = toc + le16(o, 42)? as usize;
        // El nodo raíz reserva el final para la descripción del árbol.
        let fin = o.len() - if marcas & 1 != 0 { 40 } else { 0 };
        let mut v = vec![];
        for k in 0..n.min(o.len()) {
            let (ko, kl, vo, vl);
            if fijo {
                // Solo el mapa de objetos usa claves de tamaño fijo.
                let i = toc + k * 4;
                (ko, kl, vo, vl) = (le16(o, i)?, 16, le16(o, i + 2)?, if hoja { 16 } else { 8 });
            } else {
                let i = toc + k * 8;
                (ko, kl, vo, vl) = (le16(o, i)?, le16(o, i + 2)?, le16(o, i + 4)?, le16(o, i + 6)?);
            }
            // 0xffff: clave sin valor.
            if vo == 0xffff {
                continue;
            }
            let vi = fin.checked_sub(vo as usize).ok_or("nodo dañado")?;
            v.push((tramo(o, claves + ko as usize, kl as usize)?, tramo(o, vi, vl as usize)?));
        }
        Ok((hoja, v))
    }
    fn mapa(&self, oid: u64, xid: u64, avisos: &mut Vec<String>) -> Res<Mapa> {
        let o = self.objeto(oid)?;
        let mut m = Mapa::new();
        for (k, d) in self.arbol(le64(o, 48)?, None, avisos)? {
            let (id, x, dir) = (le64(k, 0)?, le64(k, 8)?, le64(d, 8)?);
            // Marca 1: borrado.
            if x <= xid && le32(d, 0)? & 1 == 0 && m.get(&id).is_none_or(|v| v.0 < x) {
                m.insert(id, (x, dir));
            }
        }
        Ok(m)
    }
}

#[derive(Default)]
struct Inodo {
    privado: u64,
    largo: usize,
    comprimido: bool,
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let bloque = lu(b, 36)?;
    if !(4096..=65536).contains(&bloque) || !bloque.is_power_of_two() {
        return Err("contenedor APFS dañado".into());
    }
    let d = Disco { b, bloque };
    // El primer bloque puede ser antiguo: manda el superbloque válido con la transacción más alta.
    let (zona, n) = (le64(b, 112)?, le32(b, 104)? & 0x7fff_ffff);
    let mut mejor = tramo(b, 0, bloque)?;
    for i in 0..n.min(100_000) as u64 {
        if let Ok(o) = d.objeto(zona.saturating_add(i)) && es(o) && le64(o, 16)? > le64(mejor, 16)? {
            mejor = o;
        }
    }
    let xid = le64(mejor, 16)?;
    let mut avisos = vec![];
    let mapa = d.mapa(le64(mejor, 160)?, xid, &mut avisos)?;
    let mut volumenes = vec![];
    for i in 0..100 {
        let oid = le64(mejor, 184 + i * 8)?;
        if oid != 0 {
            match mapa.get(&oid) {
                Some(m) => volumenes.push(m.1),
                None => avisos.push("volumen que no está en el mapa".into()),
            }
        }
    }
    let varios = volumenes.len() > 1;
    for v in volumenes {
        let o = d.objeto(v)?;
        let nombre = cadena(tramo(o, 704, 256)?);
        let prefijo = if varios { format!("{}/", sanear(&nombre)) } else { String::new() };
        if let Err(e) = volumen(&d, o, xid, &prefijo, s, &mut avisos) {
            if e == TOPE {
                return Err(e);
            }
            avisos.push(format!("volumen {nombre:?}: {e}"));
        }
    }
    avisos.into_iter().for_each(|a| s.aviso(a));
    Ok(())
}

fn volumen(d: &Disco, o: &[u8], xid: u64, prefijo: &str, s: &mut Salida, avisos: &mut Vec<String>) -> Res<()> {
    if o.get(32..36) != Some(b"APSB") {
        return Err("superbloque dañado".into());
    }
    let incompat = le64(o, 56)?;
    if le64(o, 264)? & 1 == 0 {
        return Err("está cifrado".into());
    }
    if incompat & 0x20 != 0 {
        return Err("volumen sellado del sistema, no admitido".into());
    }
    let con_hash = incompat & 9 != 0;
    let mapa = d.mapa(le64(o, 128)?, xid, avisos)?;
    let mut inodos: HashMap<u64, Inodo> = HashMap::new();
    let mut extensiones: HashMap<u64, Vec<(usize, usize, u64)>> = HashMap::new();
    let mut hijos: HashMap<u64, Vec<(String, u64, u16)>> = HashMap::new();
    let mut atributos: HashMap<(u64, &str), (bool, &[u8])> = HashMap::new();
    for (k, v) in d.arbol(le64(o, 136)?, Some(&mapa), avisos)? {
        let c = le64(k, 0)?;
        let id = c & 0x0fff_ffff_ffff_ffff;
        match c >> 60 {
            3 => {
                let mut x = Inodo { privado: le64(v, 8)?, largo: 0, comprimido: le32(v, 68)? & 0x20 != 0 };
                if v.len() >= 96 {
                    let n = le16(v, 92)? as usize;
                    let mut i = 96 + n * 4;
                    for f in 0..n {
                        let (tipo, l) = (v.get(96 + f * 4).copied().unwrap_or(0), le16(v, 96 + f * 4 + 2)? as usize);
                        if tipo == 8 {
                            x.largo = us(le64(v, i)?)?;
                        }
                        i += l.next_multiple_of(8);
                    }
                }
                inodos.insert(id, x);
            }
            4 => {
                let n = tramo(k, 10, le16(k, 8)? as usize)?;
                for a in ["com.apple.decmpfs", "com.apple.ResourceFork"] {
                    if n.strip_suffix(b"\0").unwrap_or(n) == a.as_bytes() {
                        atributos.insert((id, a), (le16(v, 0)? & 1 != 0, tramo(v, 4, le16(v, 2)? as usize)?));
                    }
                }
            }
            8 => extensiones.entry(id).or_default().push((us(le64(k, 8)?)?, us(le64(v, 0)? & 0xff_ffff_ffff_ffff)?, le64(v, 8)?)),
            9 => {
                let n = if con_hash { tramo(k, 12, (le32(k, 8)? & 0x3ff) as usize)? } else { tramo(k, 10, le16(k, 8)? as usize)? };
                hijos.entry(id).or_default().push((cadena(n), le64(v, 0)?, le16(v, 16)? & 15));
            }
            _ => {}
        }
    }
    let flujo = |id: u64, largo: usize, queda: usize| -> Res<Vec<u8>> {
        if largo > queda {
            return Err(TOPE.into());
        }
        // Las extensiones cubren todo el archivo, huecos incluidos: si no, faltan datos.
        let cubierto = extensiones.get(&id).into_iter().flatten().fold(0usize, |a, x| a.saturating_add(x.1));
        if cubierto < largo {
            return Err("faltan extensiones del archivo".into());
        }
        let mut v = vec![0; largo];
        for (pos, n, bloque) in extensiones.get(&id).map(Vec::as_slice).unwrap_or_default() {
            // El bloque 0 señala un hueco.
            if *pos >= largo || *bloque == 0 {
                continue;
            }
            let n = (*n).min(largo - pos);
            v[*pos..pos + n].copy_from_slice(tramo(d.b, us(*bloque)?.checked_mul(d.bloque).ok_or("extensión dañada")?, n)?);
        }
        Ok(v)
    };
    // La carpeta raíz es siempre el inodo 2.
    let (mut pila, mut vistas) = (vec![(String::new(), 2u64)], HashSet::new());
    while let Some((dir, id)) = pila.pop() {
        if !vistas.insert(id) {
            avisos.push(format!("{dir}: carpeta repetida en un ciclo"));
            continue;
        }
        for (n, hijo, tipo) in hijos.get(&id).map(Vec::as_slice).unwrap_or_default() {
            let ruta = format!("{dir}/{n}");
            match tipo {
                4 => pila.push((ruta, *hijo)),
                8 => {
                    let datos = (|| {
                        let x = inodos.get(hijo).ok_or("falta su inodo")?;
                        if !x.comprimido {
                            return flujo(x.privado, x.largo, s.queda());
                        }
                        let leer = |a: &'static str| -> Res<Vec<u8>> {
                            let (aparte, v) = atributos.get(&(*hijo, a)).ok_or("falta su descripción de compresión")?;
                            if *aparte { flujo(le64(v, 0)?, us(le64(v, 8)?)?, d.b.len()) } else { Ok(v.to_vec()) }
                        };
                        hfs::descomprimir(&leer("com.apple.decmpfs")?, || leer("com.apple.ResourceFork"), s.queda())
                    })();
                    s.intentar(&format!("{prefijo}{ruta}"), datos)?;
                }
                _ => s.especiales += 1,
            }
        }
    }
    Ok(())
}
