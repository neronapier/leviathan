//! Lecturas acotadas sobre bytes en orden «little endian».

pub fn arr<const N: usize>(b: &[u8], p: usize) -> Option<[u8; N]> {
    b.get(p..p.checked_add(N)?)?.try_into().ok()
}
pub fn u16(b: &[u8], p: usize) -> Option<u16> {
    arr(b, p).map(u16::from_le_bytes)
}
pub fn u32(b: &[u8], p: usize) -> Option<u32> {
    arr(b, p).map(u32::from_le_bytes)
}
pub fn u64(b: &[u8], p: usize) -> Option<u64> {
    arr(b, p).map(u64::from_le_bytes)
}
/// Lecturas en el orden de bytes del archivo.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Orden {
    pub mayor: bool,
}
impl Orden {
    pub fn u16(self, b: &[u8], p: usize) -> Option<u16> {
        u16(b, p).map(|v| if self.mayor { v.swap_bytes() } else { v })
    }
    pub fn u32(self, b: &[u8], p: usize) -> Option<u32> {
        u32(b, p).map(|v| if self.mayor { v.swap_bytes() } else { v })
    }
    pub fn u64(self, b: &[u8], p: usize) -> Option<u64> {
        u64(b, p).map(|v| if self.mayor { v.swap_bytes() } else { v })
    }
}
/// Trozo `[p, p+n)` recortado al final de los datos.
pub fn trozo(b: &[u8], p: u64, n: u64) -> &[u8] {
    let ini = usize::try_from(p).unwrap_or(usize::MAX).min(b.len());
    let fin = usize::try_from(p.saturating_add(n)).unwrap_or(usize::MAX).min(b.len());
    &b[ini..fin.max(ini)]
}
/// Texto hasta el primer cero, de 4 KiB como mucho.
pub fn cadena(b: &[u8], p: usize) -> Option<String> {
    let s = b.get(p..)?;
    let s = &s[..s.len().min(4096)];
    let n = s.iter().position(|&c| c == 0)?;
    Some(String::from_utf8_lossy(&s[..n]).into_owned())
}
pub fn uleb(b: &[u8], p: &mut usize) -> Option<u64> {
    let (mut v, mut d) = (0u64, 0u32);
    loop {
        let c = *b.get(*p)?;
        *p += 1;
        if d < 64 {
            v |= u64::from(c & 0x7f) << d;
        }
        d += 7;
        if c & 0x80 == 0 {
            return Some(v);
        }
        if d > 70 {
            return None;
        }
    }
}
pub fn sleb(b: &[u8], p: &mut usize) -> Option<i64> {
    let ini = *p;
    let v = uleb(b, p)?;
    let bits = (*p - ini) as u32 * 7;
    let ultimo = *b.get(*p - 1)?;
    Some(if bits < 64 && ultimo & 0x40 != 0 { (v | (u64::MAX << bits)) as i64 } else { v as i64 })
}
