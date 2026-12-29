//! Instrucciones de Hermes: tablas por versión y decodificación.
use super::formato::{u16e, u32e, u64e};
use rustc_hash::FxHashMap;
use std::sync::OnceLock;

pub struct Tabla {
    pub ops: Vec<(&'static str, &'static str)>,
    pub internas: Vec<&'static str>,
}

pub fn tabla(version: u32) -> Option<&'static Tabla> {
    static T: OnceLock<FxHashMap<u32, Tabla>> = OnceLock::new();
    T.get_or_init(|| {
        let mut m: FxHashMap<u32, Tabla> = FxHashMap::default();
        for l in include_str!("tablas.txt").lines().filter(|l| !l.starts_with('#')) {
            let mut p = l.split(' ');
            let (q, v) = (p.next(), p.next().and_then(|v| v.parse().ok()).unwrap_or(0));
            let t = m.entry(v).or_insert_with(|| Tabla { ops: vec![], internas: vec![] });
            if q == Some("I") { t.ops = p.map(|o| o.split_once(':').unwrap_or((o, ""))).collect() } else { t.internas = p.collect() }
        }
        m
    }).get(&version)
}

#[derive(Clone, Debug)]
pub struct Instr {
    pub pos: u32,
    pub fin: u32,
    pub op: &'static str,
    pub tipos: &'static str,
    pub a: [u64; 6],
}

impl Instr {
    pub fn r(&self, i: usize) -> u32 { self.a[i] as u32 }
    pub fn salto(&self) -> Option<i64> {
        let i = self.tipos.bytes().position(|t| t == b'a' || t == b'A')?;
        Some(self.pos as i64 + self.a[i] as i64)
    }
}

/// Decodifica el código de una función. `cod` empieza en la función y puede incluir lo que la sigue
/// (las tablas de salto van detrás del código). `base` es su posición en el archivo, de la que depende la alineación.
pub fn decodificar(t: &Tabla, cod: &[u8], base: usize, tam: usize) -> Result<Vec<Instr>, String> {
    let mut v = vec![];
    let mut p = 0;
    let mut fin = tam;
    while p < fin {
        let pos = p;
        let o = *cod.get(p).ok_or("código cortado")?;
        let &(op, tipos) = t.ops.get(o as usize).ok_or_else(|| format!("instrucción {o:#x} desconocida en {pos}"))?;
        p += 1;
        let mut a = [0u64; 6];
        for (i, c) in tipos.bytes().enumerate() {
            let c4 = || u32e(cod, p).ok_or("código cortado");
            let (x, n) = match c {
                b'r' | b'b' | b's' => (*cod.get(p).ok_or("código cortado")? as u64, 1),
                b'a' => (*cod.get(p).ok_or("código cortado")? as i8 as i64 as u64, 1),
                b'h' | b't' => (u16e(cod, p).ok_or("código cortado")? as u64, 2),
                b'A' | b'i' => (c4()? as i32 as i64 as u64, 4),
                b'd' => (u64e(cod, p).ok_or("código cortado")?, 8),
                _ => (c4()? as u64, 4),
            };
            a[i] = x;
            p += n;
        }
        // El tamaño declarado incluye las tablas de salto, que empiezan alineadas tras la última instrucción.
        if op.ends_with("SwitchImm") {
            let i = if op == "StringSwitchImm" { 2 } else { 1 };
            fin = fin.min(((base as u64 + pos as u64 + a[i]).next_multiple_of(4) - base as u64).min(tam as u64) as usize);
        }
        if p > tam { return Err("código cortado".into()) }
        v.push(Instr { pos: pos as u32, fin: p as u32, op, tipos, a });
    }
    Ok(v)
}
