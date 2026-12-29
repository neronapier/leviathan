//! Hace `src/unity/vorbis.lzma`: las cabeceras de códigos que da libvorbis para cada frecuencia, número de canales y calidad.
//! FMOD codifica con libvorbis, pero guarda solo el CRC32 de esa cabecera. No forma parte del programa; se usa así:
//!   rustc -O -l vorbisenc -l vorbis -l ogg datos/vorbis.rs -o /ruta/temporal/vorbis && /ruta/temporal/vorbis > cabeceras
//!   xz --format=lzma -9e < cabeceras > src/unity/vorbis.lzma
//! Cada una: tamaños de bloque (dos exponentes de 2 en un byte), número de bytes (u16) y los bytes. Hechas con libvorbis 1.3.7.
use std::ffi::{c_int, c_long, c_void};
use std::io::Write;

#[repr(C)]
struct Paquete {
    datos: *const u8,
    bytes: c_long,
    principio: c_long,
    fin: c_long,
    posicion: i64,
    numero: i64,
}
unsafe extern "C" {
    fn vorbis_info_init(i: *mut c_void);
    fn vorbis_info_clear(i: *mut c_void);
    fn vorbis_info_blocksize(i: *mut c_void, cual: c_int) -> c_int;
    fn vorbis_comment_init(c: *mut c_void);
    fn vorbis_comment_clear(c: *mut c_void);
    fn vorbis_encode_init_vbr(i: *mut c_void, canales: c_long, hz: c_long, calidad: f32) -> c_int;
    fn vorbis_analysis_init(d: *mut c_void, i: *mut c_void) -> c_int;
    fn vorbis_analysis_headerout(d: *mut c_void, c: *mut c_void, a: *mut Paquete, b: *mut Paquete, x: *mut Paquete) -> c_int;
    fn vorbis_dsp_clear(d: *mut c_void);
}
fn main() {
    let mut vistas = std::collections::HashSet::new();
    let mut o = std::io::stdout().lock();
    for canales in 1..=8 {
        for hz in [4000, 8000, 11000, 11025, 16000, 22050, 24000, 32000, 44100, 48000, 96000] {
            for q in -10..=100 {
                // Las estructuras de la biblioteca ocupan menos de 256 bytes.
                let (mut i, mut c, mut d) = ([0u64; 64], [0u64; 64], [0u64; 64]);
                let (i, c, d) = (i.as_mut_ptr().cast(), c.as_mut_ptr().cast(), d.as_mut_ptr().cast());
                unsafe {
                    vorbis_info_init(i);
                    if vorbis_encode_init_vbr(i, canales, hz, q as f32 / 100.0) == 0 {
                        vorbis_comment_init(c);
                        vorbis_analysis_init(d, i);
                        let mut p: [Paquete; 3] = std::mem::zeroed();
                        let [x, y, z] = &mut p;
                        assert_eq!(vorbis_analysis_headerout(d, c, x, y, z), 0);
                        let b = std::slice::from_raw_parts(z.datos, z.bytes as usize);
                        let bloques = vorbis_info_blocksize(i, 0).trailing_zeros() as u8 | (vorbis_info_blocksize(i, 1).trailing_zeros() as u8) << 4;
                        if vistas.insert((bloques, b.to_vec())) {
                            o.write_all(&[bloques]).unwrap();
                            o.write_all(&(b.len() as u16).to_le_bytes()).unwrap();
                            o.write_all(b).unwrap();
                        }
                        vorbis_dsp_clear(d);
                        vorbis_comment_clear(c);
                    }
                    vorbis_info_clear(i);
                }
            }
        }
    }
    eprintln!("{} cabeceras", vistas.len());
}
