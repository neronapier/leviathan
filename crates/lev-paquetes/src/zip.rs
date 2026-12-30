//! ZIP y derivados. Se guía por el directorio central, como hacen Java y Android: las cabeceras
//! locales pueden mentir.
use crate::{Clave, util::*};
use std::io::Read;

pub fn es(b: &[u8]) -> bool {
    b.starts_with(b"PK\x03\x04") || b.starts_with(b"PK\x05\x06")
}
fn tiene(b: &[u8], n: &[&str]) -> bool {
    es(b) && directorio(b).is_ok_and(|v| n.iter().all(|n| v.iter().any(|e| e.nombre == *n || (n.starts_with('.') && e.nombre.ends_with(n)))))
}
pub fn es_apk(b: &[u8]) -> bool {
    tiene(b, &["AndroidManifest.xml", ".dex"])
}
pub fn es_jar(b: &[u8]) -> bool {
    tiene(b, &["META-INF/MANIFEST.MF"])
}

struct Ent {
    nombre: String,
    metodo: u16,
    cifrado: bool,
    enlace: bool,
    comp: usize,
    largo: usize,
    crc: u32,
    pos: usize,
    /// Su ficha en el directorio central.
    ficha: (usize, usize),
}

fn directorio(b: &[u8]) -> Res<Vec<Ent>> {
    // El final va seguido de un comentario de hasta 64 KiB.
    let desde = b.len().saturating_sub(22 + 65535);
    let fin = memchr::memmem::rfind(&b[desde..], b"PK\x05\x06").ok_or("archivo cortado: falta el directorio central, que va al final")? + desde;
    let (mut n, mut tam, mut pos) = (le16(b, fin + 10)? as u64, le32(b, fin + 12)? as u64, le32(b, fin + 16)? as u64);
    let mut corte = fin;
    if let Some(l) = fin.checked_sub(20).filter(|l| b[*l..].starts_with(b"PK\x06\x07")) {
        let z = us(le64(b, l + 8)?)?;
        if tramo(b, z, 4)? == b"PK\x06\x06" {
            (n, tam, pos) = (le64(b, z + 32)?, le64(b, z + 40)?, le64(b, z + 48)?);
            corte = z;
        }
    }
    let (tam, pos) = (us(tam)?, us(pos)?);
    // Un ZIP pegado a otro archivo tiene sus desplazamientos corridos.
    let real = corte.checked_sub(tam).ok_or("directorio central dañado")?;
    let base = real.checked_sub(pos).ok_or("directorio central dañado")?;
    let mut v = vec![];
    let mut i = real;
    for _ in 0..n {
        if tramo(b, i, 4)? != b"PK\x01\x02" {
            return Err("directorio central dañado".into());
        }
        let (ln, le, lc) = (le16(b, i + 28)? as usize, le16(b, i + 30)? as usize, le16(b, i + 32)? as usize);
        let extra = tramo(b, i + 46 + ln, le)?;
        let (mut largo, mut comp, mut p) = (le32(b, i + 24)? as u64, le32(b, i + 20)? as u64, le32(b, i + 42)? as u64);
        let mut j = 0;
        while let Ok(id) = le16(extra, j) {
            let l = le16(extra, j + 2).unwrap_or(0) as usize;
            if id == 1 {
                let mut k = j + 4;
                for x in [&mut largo, &mut comp, &mut p] {
                    if *x == 0xffff_ffff {
                        *x = le64(extra, k)?;
                        k += 8;
                    }
                }
            }
            j += 4 + l;
        }
        v.push(Ent {
            nombre: String::from_utf8_lossy(tramo(b, i + 46, ln)?).into_owned(),
            metodo: le16(b, i + 10)?,
            cifrado: le16(b, i + 8)? & 1 != 0,
            enlace: b[i + 5] == 3 && (le32(b, i + 38)? >> 28) == 0o12,
            comp: us(comp)?,
            largo: us(largo)?,
            crc: le32(b, i + 16)?,
            pos: suma(base, us(p)?)?,
            ficha: (i, 46 + ln + le),
        });
        i += 46 + ln + le + lc;
    }
    Ok(v)
}

/// Un archivo cifrado, con la biblioteca `zip`: se le da un ZIP con solo ese archivo, para que el resto, sea como sea, no
/// influya.
fn descifrar(b: &[u8], e: &Ent, queda: usize, clave: Option<&Clave>) -> Res<Vec<u8>> {
    use zip::result::ZipError;
    let mut ficha = tramo(b, e.ficha.0, e.ficha.1)?.to_vec();
    if le16(&ficha, 8)? & 0x40 != 0 {
        return Err("va cifrado con el sistema propio de PKWARE, que no se abre".into());
    }
    let clave = clave.ok_or(crate::clave::FALTA)?;
    if e.largo > queda || e.comp > queda {
        return Err(TOPE.into());
    }
    if tramo(b, e.pos, 4)? != b"PK\x03\x04" {
        return Err("cabecera local dañada".into());
    }
    let cab = 30 + le16(b, e.pos + 26)? as usize + le16(b, e.pos + 28)? as usize;
    let mut uno = tramo(b, e.pos, suma(cab, e.comp)?)?.to_vec();
    let inicio = u32::try_from(uno.len()).map_err(|_| "un archivo cifrado de más de 4 GB no se abre")?;
    ficha[32..34].fill(0);
    ficha[42..46].fill(0);
    let largo = ficha.len() as u32;
    uno.extend(ficha);
    uno.extend(b"PK\x05\x06\0\0\0\0\x01\0\x01\0");
    uno.extend(largo.to_le_bytes());
    uno.extend(inicio.to_le_bytes());
    uno.extend([0, 0]);
    let aes = e.metodo == 99;
    protegido(|| {
        let mut z = zip::ZipArchive::new(std::io::Cursor::new(uno)).map_err(|e| e.to_string())?;
        let mut f = z.by_index_decrypt(0, clave.bytes()).map_err(|e| match e {
            ZipError::InvalidPassword => crate::clave::NO_ES.to_string(),
            ZipError::UnsupportedArchive(_) => "su compresión no se admite dentro de un cifrado".into(),
            e => e.to_string(),
        })?;
        let mut v = vec![];
        // ZipCrypto solo comprueba un byte de la clave: una de cada 256 malas llega hasta aquí.
        let mal = || if aes { "está dañado: no coincide su comprobación".to_string() } else { crate::clave::NO_SE_SABE.into() };
        std::io::Read::take(&mut f, e.largo as u64 + 1).read_to_end(&mut v).map_err(|_| mal())?;
        exacto(v, e.largo).map_err(|_| mal())
    })
}

fn extraer(b: &[u8], e: &Ent, queda: usize) -> Res<Vec<u8>> {
    if e.largo > queda {
        return Err(TOPE.into());
    }
    if tramo(b, e.pos, 4)? != b"PK\x03\x04" {
        return Err("cabecera local dañada".into());
    }
    let ini = e.pos + 30 + le16(b, e.pos + 26)? as usize + le16(b, e.pos + 28)? as usize;
    let d = tramo(b, ini, e.comp)?;
    let max = e.largo;
    let v = match e.metodo {
        0 => d.to_vec(),
        8 => inflar(d, max)?,
        9 => inflar64(d, max)?,
        12 => bzip2(d, max)?,
        93 => zstd(d, max)?,
        95 => xz(d, max)?,
        14 => {
            // Versión (2), tamaño de propiedades (2), propiedades (5) y datos.
            let p = tramo(d, 4, 1)?[0] as u32;
            lzma_crudo(d.get(9..).ok_or("LZMA truncado")?, max, (p % 9, p / 9 % 5, p / 45))?
        }
        // Android trata cualquier método desconocido como «sin comprimir»; algunos APK lo aprovechan.
        m if e.comp == e.largo => {
            let _ = m;
            d.to_vec()
        }
        m => return Err(format!("método de compresión {m} no admitido")),
    };
    let v = exacto(v, e.largo)?;
    let mut c = flate2::Crc::new();
    c.update(&v);
    if c.sum() != e.crc {
        return Err("la suma CRC no coincide".into());
    }
    Ok(v)
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    for e in directorio(b)? {
        if e.nombre.ends_with('/') && e.largo == 0 {
            continue;
        }
        if e.enlace {
            s.especiales += 1;
            continue;
        }
        let r = if e.cifrado { descifrar(b, &e, s.queda(), s.clave.as_ref()) } else { extraer(b, &e, s.queda()) };
        s.clave_buena |= e.cifrado && r.is_ok();
        s.intentar(&e.nombre, r)?;
    }
    Ok(())
}
