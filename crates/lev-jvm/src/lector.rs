//! Lectura de enteros con comprobación de límites.
pub struct Lector<'a> {
    pub b: &'a [u8],
    pub p: usize,
}

pub type R<T> = Result<T, String>;

impl<'a> Lector<'a> {
    pub fn nuevo(b: &'a [u8]) -> Self {
        Lector { b, p: 0 }
    }
    pub fn en(b: &'a [u8], p: usize) -> Self {
        Lector { b, p }
    }
    pub fn bytes(&mut self, n: usize) -> R<&'a [u8]> {
        let f = self.p.checked_add(n).ok_or("tamaño desbordado")?;
        let r = self.b.get(self.p..f).ok_or_else(|| format!("datos truncados en {:#x}", self.p))?;
        self.p = f;
        Ok(r)
    }
    pub fn resto(&self) -> usize {
        self.b.len().saturating_sub(self.p)
    }
    pub fn u1(&mut self) -> R<u8> {
        Ok(self.bytes(1)?[0])
    }
    pub fn u2(&mut self) -> R<u16> {
        let b = self.bytes(2)?;
        Ok(u16::from_be_bytes([b[0], b[1]]))
    }
    pub fn u4(&mut self) -> R<u32> {
        let b = self.bytes(4)?;
        Ok(u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
    }
    pub fn l2(&mut self) -> R<u16> {
        let b = self.bytes(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }
    pub fn l4(&mut self) -> R<u32> {
        let b = self.bytes(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }
    pub fn uleb(&mut self) -> R<u32> {
        let mut r = 0u32;
        for i in 0..5 {
            let b = self.u1()?;
            r |= ((b & 0x7f) as u32).wrapping_shl(7 * i);
            if b & 0x80 == 0 {
                return Ok(r);
            }
        }
        Err("ULEB128 no válido".into())
    }
    pub fn sleb(&mut self) -> R<i32> {
        let mut r = 0i64;
        for i in 0..5 {
            let b = self.u1()?;
            r |= ((b & 0x7f) as i64) << (7 * i);
            if b & 0x80 == 0 {
                if b & 0x40 != 0 {
                    r |= -1i64 << (7 * (i + 1));
                }
                return Ok(r as i32);
            }
        }
        Err("SLEB128 no válido".into())
    }
}

/// UTF-8 modificado de Java a unidades UTF-16.
pub fn mutf8(b: &[u8]) -> Vec<u16> {
    let mut v = Vec::with_capacity(b.len());
    let mut i = 0;
    let g = |i: usize| b.get(i).copied().unwrap_or(0) as u16;
    while i < b.len() {
        let c = b[i] as u16;
        if c < 0x80 {
            v.push(c);
            i += 1;
        } else if c >> 5 == 6 {
            v.push((c & 0x1f) << 6 | g(i + 1) & 0x3f);
            i += 2;
        } else {
            v.push((c & 0xf) << 12 | (g(i + 1) & 0x3f) << 6 | g(i + 2) & 0x3f);
            i += 3;
        }
    }
    v
}

pub fn mutf8_texto(b: &[u8]) -> String {
    if b.is_ascii() {
        return String::from_utf8_lossy(b).into_owned();
    }
    String::from_utf16_lossy(&mutf8(b))
}
