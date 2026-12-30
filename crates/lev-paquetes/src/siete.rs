//! 7z, mediante sevenz-rust2.
use crate::clave::{FALTA, NO_SE_SABE};
use crate::util::*;
use sevenz_rust2::{Archive, BlockDecoder, EncoderMethod, Error, Password};
use std::io::Cursor;

/// Memoria máxima por diccionario, en KiB.
const MEM: usize = 1 << 20;
/// Identificador de su cifrado, con su largo delante.
const AES: &[u8] = b"\x06\xf1\x07\x01";

pub fn es(b: &[u8]) -> bool {
    b.starts_with(b"7z\xbc\xaf\x27\x1c")
}
/// Las vueltas que pide su cifrado, si se leen sin abrirlo.
fn vueltas(b: &[u8]) -> String {
    memchr::memmem::rfind(b, AES).and_then(|i| b.get(i + 5)).map_or(String::new(), |x| format!(" (2^{}, y el tope es 2^24)", x & 63))
}
pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let clave = s.clave.as_ref().map_or_else(Password::empty, |c| Password::new(c.texto()));
    let pega = |e: Error, cifrado: bool| match e {
        Error::PasswordRequired => FALTA.to_string(),
        Error::Unsupported(_) | Error::MaxMemLimited { .. } => e.to_string(),
        Error::MaybeBadPassword(_) | Error::ChecksumVerificationFailed | Error::Io(..) if cifrado => NO_SE_SABE.into(),
        e if e.to_string().contains("num_cycles_power") => format!("pide derivar la clave con más vueltas de las que se admiten{}", vueltas(b)),
        e => e.to_string(),
    };
    // El propio índice puede ir cifrado: lo dice la cabecera que lo describe.
    let indice = lu(b, 12).ok().zip(lu(b, 20).ok()).and_then(|(i, n)| tramo(b, i.checked_add(32)?, n).ok()).filter(|d| d.first() == Some(&0x17));
    let indice = indice.is_some_and(|d| memchr::memmem::find(d, AES).is_some());
    let mut c = Cursor::new(b);
    let a = Archive::read_with_memory_limit(&mut c, &clave, MEM);
    let a = match a {
        Ok(a) => a,
        Err(e) => match pega(e, indice && !clave.is_empty()) {
            p if crate::Pega::de(&p).is_some() => return s.intentar("lista de archivos", Err(p)),
            p => return Err(format!("índice ilegible: {p}")),
        },
    };
    s.clave_buena |= indice;
    for f in a.files.iter().filter(|f| !f.has_stream && !f.is_directory) {
        s.poner(&f.name, vec![])?;
    }
    for i in 0..a.blocks.len() {
        let mut tope = None;
        let cifrado = a.blocks[i].coders.iter().any(|c| c.encoder_method_id() == EncoderMethod::ID_AES256_SHA256);
        let (mut buena, mut pegas) = (false, false);
        let r = protegido(|| {
            BlockDecoder::new_with_memory_limit(1, MEM, i, &a, &clave, &mut c)
                .for_each_entries(&mut |f, r| {
                    if f.is_directory || !f.has_stream {
                        return Ok(true);
                    }
                    let d = leer_max(r, s.queda().min(usize::try_from(f.size).unwrap_or(0)));
                    let ok = d.is_ok();
                    if !ok && !cifrado {
                        s.aviso("no se leyó el resto de su bloque");
                    }
                    buena |= ok && cifrado;
                    let d = if cifrado { d.map_err(|e| if e == TOPE { e } else { NO_SE_SABE.into() }) } else { d };
                    pegas |= !ok;
                    if let Err(e) = s.intentar(&f.name, d) {
                        tope = Some(e);
                    }
                    Ok(ok && tope.is_none())
                })
                .map_err(|e| pega(e, cifrado))
        });
        s.clave_buena |= buena;
        if let Some(e) = tope {
            return Err(e);
        }
        if let Err(e) = r && !(cifrado && pegas) {
            if crate::Pega::de(&e).is_some() {
                // Todo el bloque va junto: se nombran sus archivos, no el bloque.
                for f in a.files.iter().enumerate().filter(|(k, f)| f.has_stream && a.stream_map.file_block_index[*k] == Some(i)) { s.intentar(&f.1.name, Err(e.clone()))? }
            } else {
                s.aviso(format!("bloque {i}: {e}"));
            }
        }
    }
    Ok(())
}
