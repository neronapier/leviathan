//! Lector mínimo de PE: lo necesario para llegar a la cabecera CLI.

pub struct Seccion {
    pub rva: u32,
    pub tam_virtual: u32,
    pub pos: u32,
    pub tam: u32,
}

pub struct Pe<'a> {
    pub datos: &'a [u8],
    pub secciones: Vec<Seccion>,
    pub es_dll: bool,
    pub subsistema: u16,
    pub maquina: u16,
    pub cli: usize,
    pub webcil: bool,
}

pub fn u8_en(d: &[u8], p: usize) -> Option<u8> {
    d.get(p).copied()
}
pub fn u16_en(d: &[u8], p: usize) -> Option<u16> {
    let b = d.get(p..p.checked_add(2)?)?;
    Some(u16::from_le_bytes([b[0], b[1]]))
}
pub fn u32_en(d: &[u8], p: usize) -> Option<u32> {
    let b = d.get(p..p.checked_add(4)?)?;
    Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}
pub fn u64_en(d: &[u8], p: usize) -> Option<u64> {
    Some(u32_en(d, p)? as u64 | (u32_en(d, p.checked_add(4)?)? as u64) << 32)
}

impl<'a> Pe<'a> {
    pub fn leer(datos: &'a [u8]) -> Result<Pe<'a>, String> {
        let trunco = || "archivo PE truncado".to_string();
        if datos.get(..2) != Some(b"MZ") {
            return Err("no es un archivo PE (falta la firma MZ)".into());
        }
        let pe = u32_en(datos, 0x3c).ok_or_else(trunco)? as usize;
        if datos.get(pe..pe.saturating_add(4)) != Some(b"PE\0\0") {
            return Err("no es un archivo PE (falta la firma PE)".into());
        }
        let coff = pe + 4;
        let maquina = u16_en(datos, coff).ok_or_else(trunco)?;
        let n_sec = u16_en(datos, coff + 2).ok_or_else(trunco)? as usize;
        let tam_opc = u16_en(datos, coff + 16).ok_or_else(trunco)? as usize;
        let caract = u16_en(datos, coff + 18).ok_or_else(trunco)?;
        let opc = coff + 20;
        let dirs = match u16_en(datos, opc).ok_or_else(trunco)? {
            0x10b => opc + 96,
            0x20b => opc + 112,
            _ => return Err("cabecera opcional de PE desconocida".into()),
        };
        let subsistema = u16_en(datos, opc + 68).ok_or_else(trunco)?;
        let n_dirs = u32_en(datos, dirs - 4).ok_or_else(trunco)?;
        let mut secciones = Vec::new();
        for i in 0..n_sec {
            let p = opc + tam_opc + i * 40;
            let (Some(tv), Some(rva), Some(tam), Some(pos)) =
                (u32_en(datos, p + 8), u32_en(datos, p + 12), u32_en(datos, p + 16), u32_en(datos, p + 20))
            else {
                break;
            };
            secciones.push(Seccion { rva, tam_virtual: tv, pos, tam });
        }
        let mut r = Pe { datos, secciones, es_dll: caract & 0x2000 != 0, subsistema, maquina, cli: 0, webcil: false };
        if n_dirs <= 14 {
            return Err("el PE no contiene metadatos .NET (código nativo)".into());
        }
        let rva_cli = u32_en(datos, dirs + 14 * 8).ok_or_else(trunco)?;
        if rva_cli == 0 {
            return Err("el PE no contiene metadatos .NET (código nativo)".into());
        }
        r.cli = r.posicion(rva_cli).ok_or("la cabecera CLI apunta fuera del archivo")?;
        Ok(r)
    }

    /// Posición en el archivo de una dirección virtual relativa.
    pub fn posicion(&self, rva: u32) -> Option<usize> {
        for s in &self.secciones {
            let tam = s.tam.max(s.tam_virtual);
            if rva >= s.rva && rva - s.rva < tam {
                let d = rva - s.rva;
                if d >= s.tam {
                    return None;
                }
                let p = s.pos as usize + d as usize;
                return (p < self.datos.len()).then_some(p);
            }
        }
        None
    }
}
