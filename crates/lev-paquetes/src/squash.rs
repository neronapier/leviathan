//! SquashFS 4, solo o dentro de un AppImage.
use crate::util::*;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

fn superbloque(b: &[u8]) -> bool {
    b.starts_with(b"hsqs")
        && le16(b, 28) == Ok(4)
        && le16(b, 22).is_ok_and(|l| (12..=20).contains(&l) && le32(b, 12) == Ok(1 << l))
        && le64(b, 40).is_ok_and(|n| n >= 96)
}
pub fn es(b: &[u8]) -> bool {
    superbloque(b)
}
pub fn es_appimage(b: &[u8]) -> bool {
    b.starts_with(b"\x7fELF") && b.get(8..10) == Some(b"AI") && (b.get(10) == Some(&1) && crate::iso::es(b) || b.get(10) == Some(&2) && buscar(b).is_some())
}
fn buscar(b: &[u8]) -> Option<usize> {
    memchr::memmem::find_iter(b, b"hsqs").find(|i| superbloque(&b[*i..]))
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    if es_appimage(b) && b[10] == 1 {
        return crate::iso::abrir(b, s);
    }
    let i = buscar(b).ok_or("falta el sistema de archivos")?;
    Imagen::nueva(&b[i..])?.extraer(s)
}

type Bloque = Rc<(Vec<u8>, usize)>;
struct Imagen<'a> {
    b: &'a [u8],
    comp: u16,
    bloque: usize,
    /// Bloques de metadatos ya leídos, por posición.
    meta: HashMap<usize, Bloque>,
}
#[derive(Clone)]
struct Archivo {
    inicio: usize,
    largo: usize,
    tamanos: Vec<u32>,
    /// Posición y tamaño del bloque de fragmentos, y desplazamiento dentro de él.
    frag: Option<(usize, u32, usize)>,
}

fn descomprimir(comp: u16, d: &[u8], max: usize) -> Res<Vec<u8>> {
    match comp {
        1 => zlib(d, max),
        2 => lzma(d, max),
        3 => Err("compresión LZO no admitida".into()),
        4 => xz(d, max),
        5 => {
            let mut v = vec![0; max];
            let n = lz4_flex::block::decompress_into(d, &mut v).map_err(|e| format!("LZ4 dañado: {e}"))?;
            v.truncate(n);
            Ok(v)
        }
        6 => zstd(d, max),
        c => Err(format!("compresión {c} desconocida")),
    }
}

impl<'a> Imagen<'a> {
    fn nueva(b: &'a [u8]) -> Res<Self> {
        Ok(Imagen { b, comp: le16(b, 20)?, bloque: lu(b, 12)?, meta: HashMap::new() })
    }
    fn metabloque(&mut self, pos: usize) -> Res<Bloque> {
        if let Some(m) = self.meta.get(&pos) {
            return Ok(m.clone());
        }
        let c = le16(self.b, pos)? as usize;
        let d = tramo(self.b, pos + 2, c & 0x7fff)?;
        let v = if c & 0x8000 != 0 { d.to_vec() } else { descomprimir(self.comp, d, 8192)? };
        let m = Rc::new((v, pos + 2 + (c & 0x7fff)));
        self.meta.insert(pos, m.clone());
        Ok(m)
    }
    /// Lee `n` bytes de metadatos, que pueden cruzar bloques.
    fn leer(&mut self, mut pos: usize, mut off: usize, n: usize) -> Res<Vec<u8>> {
        let mut v = vec![];
        while v.len() < n {
            let m = self.metabloque(pos)?;
            let t = m.0.get(off..).filter(|t| !t.is_empty()).ok_or("metadatos dañados")?;
            v.extend(&t[..t.len().min(n - v.len())]);
            (pos, off) = (m.1, 0);
        }
        Ok(v)
    }
    fn inodo(&mut self, refe: u64, n: usize) -> Res<Vec<u8>> {
        let base = us(le64(self.b, 64)?)?;
        self.leer(suma(base, us(refe >> 16)?)?, (refe & 0xffff) as usize, n)
    }
    fn archivo(&mut self, refe: u64, extenso: bool) -> Res<Archivo> {
        let (cab, inicio, largo, nf, off);
        if extenso {
            let h = self.inodo(refe, 56)?;
            (cab, inicio, largo, nf, off) = (56, le64(&h, 16)?, le64(&h, 24)?, le32(&h, 44)?, lu(&h, 48)?);
        } else {
            let h = self.inodo(refe, 32)?;
            (cab, inicio, largo, nf, off) = (32, le32(&h, 16)? as u64, le32(&h, 28)? as u64, le32(&h, 20)?, lu(&h, 24)?);
        }
        let largo = us(largo)?;
        let n = if nf == u32::MAX { largo.div_ceil(self.bloque) } else { largo / self.bloque };
        // Cada bloque ocupa cuatro bytes en la imagen, salvo que los metadatos estén comprimidos.
        if n / 4096 > self.b.len() {
            return Err("tamaño imposible".into());
        }
        let l = self.inodo(refe, cab + n * 4)?;
        let tamanos = l[cab..].chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect();
        let frag = if nf == u32::MAX {
            None
        } else {
            let tabla = us(le64(self.b, 80)?)?;
            let p = us(le64(self.b, suma(tabla, nf as usize / 512 * 8)?)?)?;
            let e = self.leer(p, nf as usize % 512 * 16, 16)?;
            Some((us(le64(&e, 0)?)?, le32(&e, 8)?, off))
        };
        Ok(Archivo { inicio: us(inicio)?, largo, tamanos, frag })
    }

    fn extraer(&mut self, s: &mut Salida) -> Res<()> {
        let (mut pila, mut vistas, mut lista) = (vec![(String::new(), le64(self.b, 32)?)], HashSet::new(), vec![]);
        while let Some((ruta, refe)) = pila.pop() {
            if !vistas.insert(refe) {
                s.aviso(format!("{ruta}: carpeta repetida en un ciclo"));
                continue;
            }
            match self.carpeta(refe) {
                Err(e) => s.aviso(format!("{ruta}/: {e}")),
                Ok(v) => {
                    for (n, tipo, r) in v {
                        let p = format!("{ruta}/{n}");
                        match tipo {
                            1 | 8 => pila.push((p, r)),
                            2 | 9 => match self.archivo_de(r) {
                                Ok(a) => lista.push((p, a)),
                                Err(e) => s.aviso(format!("{p}: {e}")),
                            },
                            _ => s.especiales += 1,
                        }
                        if lista.len() + pila.len() > 1_000_000 {
                            return Err("contiene demasiadas entradas".into());
                        }
                    }
                }
            }
        }
        lista.sort_by(|a, b| a.0.cmp(&b.0));
        // El tamaño declarado es el que se reservará: se comprueba antes de descomprimir.
        let mut total = 0u64;
        for (_, a) in &lista {
            total = total.saturating_add(a.largo as u64);
        }
        if total > s.queda() as u64 {
            return Err(TOPE.into());
        }
        let (b, comp, bloque) = (self.b, self.comp, self.bloque);
        let frags: HashSet<(usize, u32)> = lista.iter().filter_map(|x| x.1.frag.map(|f| (f.0, f.1))).collect();
        // Muchos archivos pequeños comparten un fragmento: se descomprime una sola vez.
        let frags: HashMap<_, _> = frags.into_par_iter().map(|(p, t)| ((p, t), protegido(|| dato(b, comp, bloque, p, t)))).collect();
        let r: Vec<_> = lista.par_iter().map(|(_, a)| protegido(|| ensamblar(b, comp, bloque, a, &frags))).collect();
        for ((p, _), d) in lista.iter().zip(r) {
            s.intentar(p, d)?;
        }
        Ok(())
    }
    /// El tipo de la lista de carpeta no distingue los inodos extensos.
    fn archivo_de(&mut self, refe: u64) -> Res<Archivo> {
        match le16(&self.inodo(refe, 2)?, 0)? {
            2 => self.archivo(refe, false),
            9 => self.archivo(refe, true),
            t => Err(format!("inodo de tipo {t}, se esperaba un archivo")),
        }
    }
    fn carpeta(&mut self, refe: u64) -> Res<Vec<(String, u16, u64)>> {
        let (bloque, off, largo) = match le16(&self.inodo(refe, 2)?, 0)? {
            1 => {
                let h = self.inodo(refe, 32)?;
                (lu(&h, 16)?, le16(&h, 26)? as usize, le16(&h, 24)? as usize)
            }
            8 => {
                let h = self.inodo(refe, 40)?;
                (lu(&h, 24)?, le16(&h, 34)? as usize, lu(&h, 20)?)
            }
            _ => return Err("no es una carpeta".into()),
        };
        let mut v = vec![];
        let Some(largo) = largo.checked_sub(3).filter(|l| *l > 0) else { return Ok(v) };
        let base = suma(us(le64(self.b, 72)?)?, bloque)?;
        let d = self.leer(base, off, largo)?;
        let mut i = 0;
        while i + 12 <= d.len() {
            let (n, ini) = (lu(&d, i)?, le32(&d, i + 4)? as u64);
            i += 12;
            for _ in 0..=n.min(255) {
                let (o, tipo, ln) = (le16(&d, i)? as u64, le16(&d, i + 4)?, le16(&d, i + 6)? as usize + 1);
                v.push((String::from_utf8_lossy(tramo(&d, i + 8, ln)?).into_owned(), tipo, ini << 16 | o));
                i += 8 + ln;
            }
        }
        Ok(v)
    }
}

fn dato(b: &[u8], comp: u16, max: usize, pos: usize, t: u32) -> Res<Vec<u8>> {
    let d = tramo(b, pos, (t & 0xff_ffff) as usize)?;
    if t & 0x100_0000 != 0 { Ok(d.to_vec()) } else { descomprimir(comp, d, max) }
}
fn ensamblar(b: &[u8], comp: u16, bloque: usize, a: &Archivo, frags: &HashMap<(usize, u32), Res<Vec<u8>>>) -> Res<Vec<u8>> {
    let (mut v, mut pos) = (vec![], a.inicio);
    for t in &a.tamanos {
        let n = bloque.min(a.largo - v.len());
        if *t == 0 {
            v.resize(v.len() + n, 0);
        } else {
            v.extend(exacto(dato(b, comp, bloque, pos, *t)?, n)?);
            pos += (*t & 0xff_ffff) as usize;
        }
    }
    if let Some((p, t, off)) = a.frag {
        let f = frags.get(&(p, t)).ok_or("falta un fragmento")?.as_ref().map_err(Clone::clone)?;
        v.extend(tramo(f, off, a.largo - v.len())?);
    }
    exacto(v, a.largo)
}
