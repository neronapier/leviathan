//! Metadatos ECMA-335 (partición II, §24): raíz, montones y tablas.

use crate::pe::{Pe, u16_en, u32_en, u64_en, u8_en};

/// Tipo de columna de una tabla.
#[derive(Clone, Copy)]
enum Col {
    U2,
    U4,
    S,
    G,
    B,
    T(usize),
    C(u32, &'static [usize]),
}
use Col::*;

pub mod t {
    pub const MODULE: usize = 0x00;
    pub const TYPEREF: usize = 0x01;
    pub const TYPEDEF: usize = 0x02;
    pub const FIELD: usize = 0x04;
    pub const METHOD: usize = 0x06;
    pub const PARAM: usize = 0x08;
    pub const INTERFACEIMPL: usize = 0x09;
    pub const MEMBERREF: usize = 0x0A;
    pub const CONSTANT: usize = 0x0B;
    pub const CUSTOMATTRIBUTE: usize = 0x0C;
    pub const FIELDMARSHAL: usize = 0x0D;
    pub const DECLSECURITY: usize = 0x0E;
    pub const CLASSLAYOUT: usize = 0x0F;
    pub const FIELDLAYOUT: usize = 0x10;
    pub const STANDALONESIG: usize = 0x11;
    pub const EVENTMAP: usize = 0x12;
    pub const EVENT: usize = 0x14;
    pub const PROPERTYMAP: usize = 0x15;
    pub const PROPERTY: usize = 0x17;
    pub const METHODSEMANTICS: usize = 0x18;
    pub const METHODIMPL: usize = 0x19;
    pub const MODULEREF: usize = 0x1A;
    pub const TYPESPEC: usize = 0x1B;
    pub const IMPLMAP: usize = 0x1C;
    pub const FIELDRVA: usize = 0x1D;
    pub const ASSEMBLY: usize = 0x20;
    pub const ASSEMBLYREF: usize = 0x23;
    pub const FILE: usize = 0x26;
    pub const EXPORTEDTYPE: usize = 0x27;
    pub const MANIFESTRESOURCE: usize = 0x28;
    pub const NESTEDCLASS: usize = 0x29;
    pub const GENERICPARAM: usize = 0x2A;
    pub const METHODSPEC: usize = 0x2B;
    pub const GENERICPARAMCONSTRAINT: usize = 0x2C;
}

const NADA: usize = 99;
const TDR: Col = C(2, &[t::TYPEDEF, t::TYPEREF, t::TYPESPEC]);
const CONST_PADRE: Col = C(2, &[t::FIELD, t::PARAM, t::PROPERTY]);
const CA_PADRE: Col = C(
    5,
    &[
        t::METHOD, t::FIELD, t::TYPEREF, t::TYPEDEF, t::PARAM, t::INTERFACEIMPL, t::MEMBERREF, t::MODULE,
        t::DECLSECURITY, t::PROPERTY, t::EVENT, t::STANDALONESIG, t::MODULEREF, t::TYPESPEC, t::ASSEMBLY,
        t::ASSEMBLYREF, t::FILE, t::EXPORTEDTYPE, t::MANIFESTRESOURCE, t::GENERICPARAM, t::GENERICPARAMCONSTRAINT,
        t::METHODSPEC,
    ],
);
const CA_TIPO: Col = C(3, &[NADA, NADA, t::METHOD, t::MEMBERREF, NADA]);
const MARSHAL: Col = C(1, &[t::FIELD, t::PARAM]);
const SEGURIDAD: Col = C(2, &[t::TYPEDEF, t::METHOD, t::ASSEMBLY]);
const MR_PADRE: Col = C(3, &[t::TYPEDEF, t::TYPEREF, t::MODULEREF, t::METHOD, t::TYPESPEC]);
const SEMANTICA: Col = C(1, &[t::EVENT, t::PROPERTY]);
const MDR: Col = C(1, &[t::METHOD, t::MEMBERREF]);
const REENVIO: Col = C(1, &[t::FIELD, t::METHOD]);
const IMPLEM: Col = C(2, &[t::FILE, t::ASSEMBLYREF, t::EXPORTEDTYPE]);
const AMBITO: Col = C(2, &[t::MODULE, t::MODULEREF, t::ASSEMBLYREF, t::TYPEREF]);
const TMD: Col = C(1, &[t::TYPEDEF, t::METHOD]);

fn esquema(n: usize) -> &'static [Col] {
    match n {
        0x00 => &[U2, S, G, G, G],
        0x01 => &[AMBITO, S, S],
        0x02 => &[U4, S, S, TDR, T(t::FIELD), T(t::METHOD)],
        0x03 => &[T(t::FIELD)],
        0x04 => &[U2, S, B],
        0x05 => &[T(t::METHOD)],
        0x06 => &[U4, U2, U2, S, B, T(t::PARAM)],
        0x07 => &[T(t::PARAM)],
        0x08 => &[U2, U2, S],
        0x09 => &[T(t::TYPEDEF), TDR],
        0x0A => &[MR_PADRE, S, B],
        0x0B => &[U2, CONST_PADRE, B],
        0x0C => &[CA_PADRE, CA_TIPO, B],
        0x0D => &[MARSHAL, B],
        0x0E => &[U2, SEGURIDAD, B],
        0x0F => &[U2, U4, T(t::TYPEDEF)],
        0x10 => &[U4, T(t::FIELD)],
        0x11 => &[B],
        0x12 => &[T(t::TYPEDEF), T(t::EVENT)],
        0x13 => &[T(t::EVENT)],
        0x14 => &[U2, S, TDR],
        0x15 => &[T(t::TYPEDEF), T(t::PROPERTY)],
        0x16 => &[T(t::PROPERTY)],
        0x17 => &[U2, S, B],
        0x18 => &[U2, T(t::METHOD), SEMANTICA],
        0x19 => &[T(t::TYPEDEF), MDR, MDR],
        0x1A => &[S],
        0x1B => &[B],
        0x1C => &[U2, REENVIO, S, T(t::MODULEREF)],
        0x1D => &[U4, T(t::FIELD)],
        0x1E => &[U4, U4],
        0x1F => &[U4],
        0x20 => &[U4, U2, U2, U2, U2, U4, B, S, S],
        0x21 => &[U4],
        0x22 => &[U4, U4, U4],
        0x23 => &[U2, U2, U2, U2, U4, B, S, S, B],
        0x24 => &[U4, T(t::ASSEMBLYREF)],
        0x25 => &[U4, U4, U4, T(t::ASSEMBLYREF)],
        0x26 => &[U4, S, B],
        0x27 => &[U4, U4, S, S, IMPLEM],
        0x28 => &[U4, U4, S, IMPLEM],
        0x29 => &[T(t::TYPEDEF), T(t::TYPEDEF)],
        0x2A => &[U2, U2, TMD, S],
        0x2B => &[MDR, B],
        0x2C => &[T(t::GENERICPARAM), TDR],
        _ => &[],
    }
}

#[derive(Default, Clone)]
struct Tabla {
    filas: u32,
    base: usize,
    tam_fila: usize,
    cols: Vec<(usize, usize)>,
}

pub struct Meta<'a> {
    pub datos: &'a [u8],
    pub version: String,
    cadenas: (usize, usize),
    blobs: (usize, usize),
    us: (usize, usize),
    tablas: Vec<Tabla>,
    pub punto_entrada: u32,
    pub recursos: (u32, u32),
    pub banderas_cli: u32,
    /// Nombres sustituidos (ensamblados ofuscados).
    pub nuevos: crate::renombrar::Renombres,
}

/// Lee un entero comprimido (§II.23.2). Devuelve valor y bytes ocupados.
pub fn comprimido(d: &[u8], p: usize) -> Option<(u32, usize)> {
    let a = *d.get(p)? as u32;
    if a & 0x80 == 0 {
        Some((a, 1))
    } else if a & 0xC0 == 0x80 {
        Some(((a & 0x3f) << 8 | *d.get(p + 1)? as u32, 2))
    } else if a & 0xE0 == 0xC0 {
        Some(((a & 0x1f) << 24 | (*d.get(p + 1)? as u32) << 16 | (*d.get(p + 2)? as u32) << 8 | *d.get(p + 3)? as u32, 4))
    } else {
        None
    }
}

impl<'a> Meta<'a> {
    pub fn leer(pe: &Pe<'a>) -> Result<Meta<'a>, String> {
        let d = pe.datos;
        let mal = || "metadatos .NET truncados".to_string();
        let rva = u32_en(d, pe.cli + 8).ok_or_else(mal)?;
        let raiz = pe.posicion(rva).ok_or("los metadatos apuntan fuera del archivo")?;
        if u32_en(d, raiz) != Some(0x424A5342) {
            return Err("falta la firma BSJB de los metadatos".into());
        }
        let largo_v = u32_en(d, raiz + 12).ok_or_else(mal)? as usize;
        let version = d
            .get(raiz + 16..(raiz + 16).saturating_add(largo_v))
            .map(|b| String::from_utf8_lossy(b).trim_end_matches('\0').to_string())
            .ok_or_else(mal)?;
        let mut p = raiz + 16 + largo_v;
        let n = u16_en(d, p + 2).ok_or_else(mal)?;
        p += 4;
        let mut m = Meta {
            datos: d,
            version,
            cadenas: (0, 0),
            blobs: (0, 0),
            us: (0, 0),
            tablas: vec![Tabla::default(); 64],
            punto_entrada: u32_en(d, pe.cli + 20).unwrap_or(0),
            recursos: (u32_en(d, pe.cli + 24).unwrap_or(0), u32_en(d, pe.cli + 28).unwrap_or(0)),
            banderas_cli: u32_en(d, pe.cli + 16).unwrap_or(0),
            nuevos: Default::default(),
        };
        let mut tab = None;
        for _ in 0..n {
            let ini = raiz.saturating_add(u32_en(d, p).ok_or_else(mal)? as usize);
            let tam = u32_en(d, p + 4).ok_or_else(mal)? as usize;
            let fin = ini.saturating_add(tam).min(d.len());
            let ini = ini.min(fin);
            p += 8;
            let ini_nombre = p;
            while u8_en(d, p).ok_or_else(mal)? != 0 {
                p += 1;
                if p - ini_nombre > 32 {
                    return Err("nombre de flujo de metadatos inválido".into());
                }
            }
            let nombre = &d[ini_nombre..p];
            p = ini_nombre + ((p - ini_nombre) / 4 + 1) * 4;
            match nombre {
                b"#Strings" if m.cadenas.1 == 0 => m.cadenas = (ini, fin),
                b"#Blob" if m.blobs.1 == 0 => m.blobs = (ini, fin),
                b"#US" if m.us.1 == 0 => m.us = (ini, fin),
                b"#~" | b"#-" if tab.is_none() => tab = Some((ini, fin)),
                _ => {}
            }
        }
        let (ini, fin) = tab.ok_or("los metadatos no tienen flujo de tablas")?;
        m.leer_tablas(ini, fin).ok_or_else(mal)?;
        Ok(m)
    }

    fn leer_tablas(&mut self, ini: usize, fin: usize) -> Option<()> {
        let d = self.datos;
        let anchos = u8_en(d, ini + 6)?;
        let validas = u64_en(d, ini + 8)?;
        let mut p = ini + 24;
        for i in 0..64 {
            if validas >> i & 1 == 1 {
                self.tablas[i].filas = u32_en(d, p)?;
                p += 4;
            }
        }
        if anchos & 0x40 != 0 {
            p += 4;
        }
        let filas: Vec<u32> = self.tablas.iter().map(|x| x.filas).collect();
        for i in 0..64 {
            if filas[i] == 0 {
                continue;
            }
            let mut off = 0;
            let mut cols = Vec::new();
            for c in esquema(i) {
                let ancho = match c {
                    U2 => 2,
                    U4 => 4,
                    S => if anchos & 1 != 0 { 4 } else { 2 },
                    G => if anchos & 2 != 0 { 4 } else { 2 },
                    B => if anchos & 4 != 0 { 4 } else { 2 },
                    T(t) => if filas[*t] > 0xffff { 4 } else { 2 },
                    C(bits, ts) => {
                        let max = ts.iter().filter(|t| **t != NADA).map(|t| filas[*t]).max().unwrap_or(0);
                        if (max as u64) << bits > 0xffff { 4 } else { 2 }
                    }
                };
                cols.push((off, ancho));
                off += ancho;
            }
            if off == 0 {
                break; // Tabla desconocida: no se puede saber dónde empieza la siguiente.
            }
            let t = &mut self.tablas[i];
            t.base = p;
            t.tam_fila = off;
            t.cols = cols;
            let caben = (fin.saturating_sub(p) / off) as u32;
            if t.filas > caben {
                t.filas = caben;
            }
            p = p.checked_add(filas[i] as usize * off)?;
        }
        Some(())
    }

    pub fn filas(&self, t: usize) -> u32 {
        self.tablas.get(t).map_or(0, |x| x.filas)
    }

    /// Celda de una tabla; las filas empiezan en 1. Fuera de rango devuelve 0.
    /// Celda de una fila. Un índice a una fila inexistente (metadatos dañados) vale como nulo.
    pub fn celda(&self, t: usize, fila: u32, col: usize) -> u32 {
        let v = self.cruda(t, fila, col);
        match esquema(t).get(col) {
            Some(T(x)) if v > self.filas(*x) => 0,
            _ => v,
        }
    }
    fn cruda(&self, t: usize, fila: u32, col: usize) -> u32 {
        let Some(tb) = self.tablas.get(t) else { return 0 };
        if fila == 0 || fila > tb.filas {
            return 0;
        }
        let Some(&(off, ancho)) = tb.cols.get(col) else { return 0 };
        let p = tb.base + (fila as usize - 1) * tb.tam_fila + off;
        if ancho == 2 { u16_en(self.datos, p).unwrap_or(0) as u32 } else { u32_en(self.datos, p).unwrap_or(0) }
    }

    /// Celda con índice codificado, ya convertida a (tabla, fila).
    pub fn codificada(&self, t: usize, fila: u32, col: usize) -> (usize, u32) {
        let v = self.celda(t, fila, col);
        match esquema(t).get(col) {
            Some(C(bits, ts)) => {
                let i = (v & ((1 << bits) - 1)) as usize;
                let x = ts.get(i).copied().unwrap_or(NADA);
                // Una fila inexistente (metadatos dañados) vale como nula.
                (x, if x != NADA && v >> bits > self.filas(x) { 0 } else { v >> bits })
            }
            _ => (NADA, 0),
        }
    }

    /// Rango de filas hijas de una columna «lista».
    pub fn rango(&self, t: usize, fila: u32, col: usize, hija: usize) -> std::ops::Range<u32> {
        let max = self.filas(hija) + 1;
        let a = self.cruda(t, fila, col).clamp(1, max);
        let b = if fila < self.filas(t) { self.cruda(t, fila + 1, col).clamp(1, max) } else { max };
        a..b.max(a)
    }

    pub fn cadena(&self, i: u32) -> &'a str {
        let (a, b) = self.cadenas;
        let p = a.saturating_add(i as usize);
        if p >= b {
            return "";
        }
        let s = &self.datos[p..b];
        let n = s.iter().position(|c| *c == 0).unwrap_or(s.len()).min(4096);
        match std::str::from_utf8(&s[..n]) {
            Ok(s) => s,
            Err(e) => std::str::from_utf8(&s[..e.valid_up_to()]).unwrap_or(""),
        }
    }

    /// El texto que trae el archivo, sin los nombres sustituidos.
    pub fn leido(&self, t: usize, fila: u32, col: usize) -> &str {
        self.cadena(self.celda(t, fila, col))
    }
    pub fn texto(&self, t: usize, fila: u32, col: usize) -> &str {
        if !self.nuevos.is_empty() {
            if let Some(s) = self.nuevos.get(&(t, fila, col)) {
                return s;
            }
        }
        self.cadena(self.celda(t, fila, col))
    }

    fn trozo(&self, monton: (usize, usize), i: u32) -> &'a [u8] {
        let (a, b) = monton;
        let p = a.saturating_add(i as usize);
        if p >= b {
            return &[];
        }
        let Some((n, k)) = comprimido(&self.datos[..b], p) else { return &[] };
        self.datos[..b].get(p + k..(p + k).saturating_add(n as usize)).unwrap_or(&[])
    }

    pub fn blob(&self, i: u32) -> &'a [u8] {
        self.trozo(self.blobs, i)
    }

    pub fn blob_de(&self, t: usize, fila: u32, col: usize) -> &'a [u8] {
        self.blob(self.celda(t, fila, col))
    }

    pub fn cadena_usuario(&self, i: u32) -> Vec<u16> {
        self.trozo(self.us, i).chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect()
    }
}
