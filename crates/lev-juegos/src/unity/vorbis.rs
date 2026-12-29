//! Vorbis de FMOD a Ogg. FMOD quita las tres cabeceras y de la de códigos deja solo el CRC32: como codifica con libvorbis,
//! esa cabecera es una de las que da la biblioteca, y van todas en `vorbis.lzma` (lo hace `datos/vorbis.rs`).
use crate::util::*;
use std::collections::HashMap;
use std::ops::Range;
use std::sync::LazyLock;

/// Ocupan 1,5 MB: se descomprimen la primera vez que hacen falta.
struct Cabeceras {
    b: Vec<u8>,
    /// Exponentes de los dos tamaños de bloque y sitio de la cabecera, por su CRC32.
    por_crc: HashMap<u32, (u8, Range<usize>)>,
}
static CABECERAS: LazyLock<Cabeceras> = LazyLock::new(|| {
    let z = include_bytes!("vorbis.lzma");
    let b = lzma_rust2::LzmaReader::new_mem_limit(&z[..], u32::MAX, None).map_err(|e| e.to_string()).and_then(|r| leer_max(r, 2 << 20)).unwrap_or_default();
    let (mut i, mut por_crc) = (0, HashMap::new());
    while let Some([bloques, x, y]) = b.get(i..i + 3) {
        let r = i + 3..i + 3 + u16::from_le_bytes([*x, *y]) as usize;
        let mut c = flate2::Crc::new();
        c.update(b.get(r.clone()).unwrap_or_default());
        i = r.end;
        por_crc.insert(c.sum(), (*bloques, r));
    }
    Cabeceras { b, por_crc }
});

struct Ogg {
    o: Vec<u8>,
    segmentos: Vec<u8>,
    datos: Vec<u8>,
    /// Muestras hasta el último paquete que acaba en la página.
    hasta: Option<u64>,
    pagina: u32,
    /// Dónde empieza la última página escrita.
    ultima: usize,
}
impl Ogg {
    /// ¿Acabó la última página a mitad de un paquete? Solo si su último segmento está lleno.
    fn sigue(&self) -> bool {
        self.pagina > 0 && self.o[self.ultima + 26 + self.o[self.ultima + 26] as usize] == 255
    }
    /// Marca la última página como final.
    fn acabar(mut self) -> Vec<u8> {
        let i = self.ultima;
        self.o[i + 5] |= 4;
        self.o[i + 22..i + 26].fill(0);
        let c = crc(&self.o[i..]);
        self.o[i + 22..i + 26].copy_from_slice(&c.to_le_bytes());
        self.o
    }
    fn paquete(&mut self, p: &[u8], hasta: u64) {
        let (trozos, resto) = p.as_chunks::<255>();
        for t in trozos { self.segmento(t, None) }
        self.segmento(resto, Some(hasta));
        if self.datos.len() > 4096 { self.cerrar() }
    }
    fn segmento(&mut self, t: &[u8], hasta: Option<u64>) {
        if self.segmentos.len() == 255 { self.cerrar() }
        self.segmentos.push(t.len() as u8);
        self.datos.extend(t);
        self.hasta = hasta.or(self.hasta);
    }
    fn cerrar(&mut self) {
        if self.segmentos.is_empty() { return }
        let i = self.o.len();
        // Si la página anterior terminó a mitad de un paquete, esta lo continúa.
        let sigue = self.sigue() as u8;
        self.ultima = i;
        self.o.extend(b"OggS\0");
        self.o.push(sigue | if self.pagina == 0 { 2 } else { 0 });
        self.o.extend(self.hasta.unwrap_or(u64::MAX).to_le_bytes());
        self.o.extend(1u32.to_le_bytes());
        self.o.extend(self.pagina.to_le_bytes());
        self.o.extend([0; 4]);
        self.o.push(self.segmentos.len() as u8);
        self.o.append(&mut self.segmentos);
        self.o.append(&mut self.datos);
        let c = crc(&self.o[i..]);
        self.o[i + 22..i + 26].copy_from_slice(&c.to_le_bytes());
        (self.hasta, self.pagina) = (None, self.pagina + 1);
    }
}
/// El CRC de Ogg: el polinomio de siempre, pero empezando por el bit alto y sin invertir.
fn crc(b: &[u8]) -> u32 {
    static TABLA: LazyLock<[u32; 256]> = LazyLock::new(|| std::array::from_fn(|i| (0..8).fold((i as u32) << 24, |c, _| c << 1 ^ if c >> 31 == 1 { 0x04c1_1db7 } else { 0 })));
    b.iter().fold(0, |c, x| c << 8 ^ TABLA[(c >> 24) as usize ^ *x as usize])
}

/// `codigos` es el CRC32 de la cabecera que falta y `muestras`, las que dura la pista.
pub fn ogg(d: &[u8], canales: u16, hz: u32, muestras: u64, codigos: u32) -> Res<Vec<u8>> {
    let c = &*CABECERAS;
    let (bloques, r) = c.por_crc.get(&codigos).ok_or_else(|| format!("Vorbis de FMOD con una cabecera de códigos desconocida ({codigos:08x})"))?;
    let canales = u8::try_from(canales).ok().filter(|c| *c > 0).ok_or("número de canales imposible")?;
    let mut o = Ogg { o: Vec::with_capacity(d.len() + d.len() / 64 + 8192), segmentos: vec![], datos: vec![], hasta: None, pagina: 0, ultima: 0 };
    o.paquete(&[&b"\x01vorbis\0\0\0\0"[..], &[canales], &hz.to_le_bytes(), &[0; 12], &[*bloques, 1]].concat(), 0);
    o.cerrar();
    o.paquete(b"\x03vorbis\0\0\0\0\0\0\0\0\x01", 0);
    o.paquete(&c.b[r.clone()], 0);
    o.cerrar();
    // libvorbis usa dos modos, bloque corto y largo, salvo si miden lo mismo.
    let (corto, largo) = (1u64 << (bloques & 15), 1u64 << (bloques >> 4));
    let (mut l, mut hasta, mut previo) = (Lector::nuevo(d, false), 0u64, None);
    while let Ok(n) = l.u16() {
        if n == 0 { break }
        let p = l.bytes(n as usize).map_err(|_| "Vorbis de FMOD cortado")?;
        // El primer bit a uno es de una cabecera, no de sonido.
        if p[0] & 1 != 0 { return Err("Vorbis de FMOD dañado".into()) }
        let este = if corto != largo && p[0] & 2 != 0 { largo } else { corto };
        // Cada bloque se solapa con el anterior: el primero todavía no da muestras.
        hasta += previo.map_or(0, |x: u64| (x + este) / 4);
        previo = Some(este);
        o.paquete(p, if muestras > 0 { hasta.min(muestras) } else { hasta });
    }
    if previo.is_none() { return Err("Vorbis de FMOD sin sonido".into()) }
    o.cerrar();
    Ok(o.acabar())
}

#[cfg(test)]
mod pruebas {
    use super::*;

    #[test]
    fn cabeceras_enteras() {
        assert_eq!(CABECERAS.por_crc.len(), 318);
        assert!(CABECERAS.por_crc.values().all(|x| CABECERAS.b[x.1.clone()].starts_with(b"\x05vorbis")));
        // La comprobación que trae el propio Ogg: CRC sin inversión del texto de prueba habitual.
        assert_eq!(crc(b"123456789"), 0x89a1_897f);
    }
    /// Un paquete largo ocupa varias páginas y se puede volver a juntar.
    #[test]
    fn paginas() {
        let codigos = CABECERAS.por_crc.iter().find(|x| x.1.0 == 0xb8).map(|x| *x.0).unwrap();
        // Cuatro bloques largos: el segundo no cabe en una página, y el tercero mide justo dos segmentos.
        let p: Vec<Vec<u8>> = [100usize, 65_100, 510, 7].iter().map(|n| (0..*n).map(|k| if k == 0 { 2 } else { k as u8 }).collect()).collect();
        let d: Vec<u8> = p.iter().flat_map(|p| [&(p.len() as u16).to_le_bytes()[..], p].concat()).chain([0, 0]).collect();
        let o = ogg(&d, 2, 44100, 2500, codigos).unwrap();
        let (mut i, mut v, mut parte, mut ultimo, mut n) = (0, vec![], Vec::<u8>::new(), (0u8, 0u64), 0);
        while i < o.len() {
            assert_eq!(&o[i..i + 5], b"OggS\0");
            assert_eq!(o[i + 5] & 1 == 1, !parte.is_empty());
            let t = o[i + 26] as usize;
            ultimo = (o[i + 5], u64::from_le_bytes(o[i + 6..i + 14].try_into().unwrap()));
            let mut k = i + 27 + t;
            for s in &o[i + 27..i + 27 + t] {
                parte.extend(&o[k..k + *s as usize]);
                k += *s as usize;
                if *s < 255 { v.push(std::mem::take(&mut parte)) }
            }
            let mut q = o[i..k].to_vec();
            q[22..26].fill(0);
            assert_eq!(o[i + 22..i + 26], crc(&q).to_le_bytes());
            assert_eq!(o[i + 18..i + 22], (n as u32).to_le_bytes());
            (i, n) = (k, n + 1);
        }
        assert_eq!(v[3..], p[..]);
        // Tres solapes de 1024 dan 3072: manda lo que dura la pista.
        assert_eq!((ultimo.0 & 4, ultimo.1), (4, 2500));
        assert!(ogg(&d[..500], 2, 44100, 0, codigos).is_err() && ogg(&d, 2, 44100, 0, 1).is_err());
    }
}
