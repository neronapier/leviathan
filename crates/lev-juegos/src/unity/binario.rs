//! Vista del ejecutable nativo (PE, ELF, Mach-O) por direcciones virtuales, con las reubicaciones relativas aplicadas.
use crate::util::*;
use object::{Object, ObjectSection, ObjectSegment, RelocationFlags, RelocationTarget};

pub struct Tramo {
    pub va: u64,
    pub datos: Vec<u8>,
    pub codigo: bool,
}
pub struct Binario {
    pub base: u64,
    pub ancho: usize,
    pub tramos: Vec<Tramo>,
    pub maquina: String,
}
impl Binario {
    pub fn abrir(b: &[u8]) -> Res<Self> {
        let o = object::File::parse(b).map_err(|e| format!("ejecutable no reconocido: {e}"))?;
        if !o.is_little_endian() {
            return Err("ejecutable de orden de bytes grande: sin soporte".into());
        }
        let mut tramos = vec![];
        let mut mete = |va: u64, d: &[u8], codigo| {
            if !d.is_empty() {
                tramos.push(Tramo { va, datos: d.to_vec(), codigo });
            }
        };
        if o.format() == object::BinaryFormat::Elf {
            for s in o.segments() {
                let x = matches!(s.flags(), object::SegmentFlags::Elf { p_flags, .. } if p_flags.0 & 1 != 0);
                mete(s.address(), s.data().unwrap_or_default(), x);
            }
        } else {
            for s in o.sections() {
                // La sección de código propia de IL2CPP se llama il2cpp y no figura como .text.
                let x = matches!(s.flags(), object::SectionFlags::Coff { characteristics, .. } if characteristics.0 & 0x2000_0020 != 0) || s.kind() == object::SectionKind::Text;
                mete(s.address(), s.data().unwrap_or_default(), x);
            }
        }
        if tramos.iter().map(|t| t.datos.len()).sum::<usize>() > TOPE {
            return Err("ejecutable demasiado grande".into());
        }
        tramos.sort_by_key(|t| t.va);
        let base = if o.format() == object::BinaryFormat::Pe { o.relative_address_base() } else { 0 };
        let mut s = Binario { base, ancho: if o.is_64() { 8 } else { 4 }, tramos, maquina: format!("{:?}", o.architecture()) };
        // En ELF los punteros se guardan como reubicaciones relativas (con el valor aparte en 64 bits).
        if o.format() == object::BinaryFormat::Elf && let Some(r) = o.dynamic_relocations() {
            for (va, r) in r {
                let relativa = matches!(r.flags(), RelocationFlags::Elf { r_type, .. } if matches!((o.architecture(), r_type.0), (object::Architecture::X86_64, 8) | (object::Architecture::Aarch64, 1027) | (object::Architecture::I386, 8) | (object::Architecture::Arm, 23)));
                if relativa && !r.has_implicit_addend() && matches!(r.target(), RelocationTarget::Absolute) {
                    s.pon(va, r.addend() as u64);
                }
            }
        }
        Ok(s)
    }
    fn tramo(&self, va: u64) -> Option<(usize, usize)> {
        let k = self.tramos.partition_point(|t| t.va <= va).checked_sub(1)?;
        let i = (va - self.tramos[k].va) as usize;
        (i < self.tramos[k].datos.len()).then_some((k, i))
    }
    fn pon(&mut self, va: u64, v: u64) {
        let n = self.ancho;
        if let Some((k, i)) = self.tramo(va) && let Some(d) = self.tramos[k].datos.get_mut(i..i + n) {
            d.copy_from_slice(&v.to_le_bytes()[..n]);
        }
    }
    pub fn bytes(&self, va: u64, n: usize) -> Res<&[u8]> {
        let (k, i) = self.tramo(va).ok_or("dirección fuera del ejecutable")?;
        tramo(&self.tramos[k].datos, i, n)
    }
    pub fn valida(&self, va: u64) -> bool {
        self.tramo(va).is_some()
    }
    pub fn codigo(&self, va: u64) -> bool {
        self.tramo(va).is_some_and(|(k, _)| self.tramos[k].codigo)
    }
    pub fn u32(&self, va: u64) -> Res<u32> {
        le32(self.bytes(va, 4)?, 0)
    }
    /// Palabra del tamaño de un puntero.
    pub fn palabra(&self, va: u64) -> Res<u64> {
        let b = self.bytes(va, self.ancho)?;
        Ok(b.iter().rev().fold(0, |v, x| v << 8 | *x as u64))
    }
    /// Palabra `k` de la tabla que empieza en `va`.
    pub fn entrada(&self, va: u64, k: usize) -> Res<u64> {
        self.palabra(va.checked_add((k * self.ancho) as u64).ok_or("dirección imposible")?)
    }
}
