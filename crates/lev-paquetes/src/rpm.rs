//! RPM: una entrada, dos cabeceras con índice y un CPIO comprimido.
use crate::{tar, util::*};

pub fn es(b: &[u8]) -> bool {
    b.starts_with(&[0xed, 0xab, 0xee, 0xdb])
}
/// Devuelve dónde acaba la cabecera que empieza en `i`.
fn cabecera(b: &[u8], i: usize) -> Res<usize> {
    if tramo(b, i, 3)? != [0x8e, 0xad, 0xe8] {
        return Err("cabecera dañada".into());
    }
    suma(i + 16, suma(bu(b, i + 8)? * 16, bu(b, i + 12)?)?)
}
pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let firma = cabecera(b, 96)?.next_multiple_of(8);
    let ini = cabecera(b, firma)?;
    let d = b.get(ini..).ok_or("truncado")?;
    let c = tar::descomprimir(d, s.queda())?;
    s.gastar(c.len())?;
    if c.starts_with(b"07070X") {
        return Err("formato de carga de RPM para archivos de más de 4 GB, no admitido".into());
    }
    if !tar::es_cpio(&c) {
        return Err("la carga no es un CPIO, o usa una compresión no admitida".into());
    }
    tar::abrir_cpio(&c, s)
}
