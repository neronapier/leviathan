//! 7z, mediante sevenz-rust2.
use crate::util::*;
use sevenz_rust2::{Archive, BlockDecoder, Password};
use std::io::Cursor;

/// Memoria máxima por diccionario, en KiB.
const MEM: usize = 1 << 20;

pub fn es(b: &[u8]) -> bool {
    b.starts_with(b"7z\xbc\xaf\x27\x1c")
}
pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let clave = Password::empty();
    let mut c = Cursor::new(b);
    let a = Archive::read_with_memory_limit(&mut c, &clave, MEM).map_err(|e| format!("índice ilegible: {e}"))?;
    for f in a.files.iter().filter(|f| !f.has_stream && !f.is_directory) {
        s.poner(&f.name, vec![])?;
    }
    for i in 0..a.blocks.len() {
        let mut tope = None;
        let r = protegido(|| {
            BlockDecoder::new_with_memory_limit(1, MEM, i, &a, &clave, &mut c)
                .for_each_entries(&mut |f, r| {
                    if f.is_directory || !f.has_stream {
                        return Ok(true);
                    }
                    let d = leer_max(r, s.queda().min(usize::try_from(f.size).unwrap_or(0)));
                    let ok = d.is_ok();
                    if !ok {
                        s.aviso("no se leyó el resto de su bloque");
                    }
                    if let Err(e) = s.intentar(&f.name, d) {
                        tope = Some(e);
                    }
                    Ok(ok && tope.is_none())
                })
                .map_err(|e| format!("bloque {i}: {e}"))
        });
        if let Some(e) = tope {
            return Err(e);
        }
        if let Err(e) = r {
            s.aviso(e);
        }
    }
    Ok(())
}
