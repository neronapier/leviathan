//! Compresiones que solo se ven en los MPQ: PKWARE, Huffman adaptable, ADPCM y ceros abreviados.
use crate::util::*;

/// Bits, del menos al más significativo de cada byte.
struct Bits<'a> {
    b: &'a [u8],
    i: usize,
}
impl Bits<'_> {
    fn uno(&mut self) -> Res<usize> {
        let v = self.b.get(self.i / 8).ok_or("datos comprimidos truncados")? >> (self.i % 8) & 1;
        self.i += 1;
        Ok(v as usize)
    }
    fn n(&mut self, n: usize) -> Res<usize> {
        (0..n).try_fold(0, |a, k| Ok(a | self.uno()? << k))
    }
}

// ------------------------------------------------------------------ PKWARE

/// Longitud de cada código: repeticiones menos una en los cuatro bits altos.
const LITERALES: &[u8] = &[
    11, 124, 8, 7, 28, 7, 188, 13, 76, 4, 10, 8, 12, 10, 12, 10, 8, 23, 8, 9, 7, 6, 7, 8, 7, 6, 55, 8, 23, 24, 12, 11, 7, 9, 11, 12, 6, 7, 22, 5, 7, 24, 6, 11, 9, 6, 7, 22, 7, 11, 38,
    7, 9, 8, 25, 11, 8, 11, 9, 12, 8, 12, 5, 38, 5, 38, 5, 11, 7, 5, 6, 21, 6, 10, 53, 8, 7, 24, 10, 27, 44, 253, 253, 253, 252, 252, 252, 13, 12, 45, 12, 45, 12, 61, 12, 45, 44, 173,
];
const LARGOS: &[u8] = &[2, 35, 36, 53, 38, 23];
const DISTANCIAS: &[u8] = &[2, 20, 53, 230, 247, 151, 248];
const BASE: [usize; 16] = [3, 2, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 40, 72, 136, 264];

/// Código de Huffman canónico, con los bits invertidos.
struct Canonico {
    cuantos: [usize; 16],
    simbolos: Vec<u8>,
}
impl Canonico {
    fn nuevo(abreviado: &[u8]) -> Self {
        let l: Vec<u8> = abreviado.iter().flat_map(|x| std::iter::repeat_n(x & 15, (x >> 4) as usize + 1)).collect();
        let mut cuantos = [0; 16];
        l.iter().for_each(|x| cuantos[*x as usize] += 1);
        let mut simbolos: Vec<u8> = (0..l.len()).map(|x| x as u8).collect();
        simbolos.sort_by_key(|s| l[*s as usize]);
        Canonico { cuantos, simbolos }
    }
    fn lee(&self, b: &mut Bits) -> Res<usize> {
        let (mut codigo, mut primero, mut i) = (0, 0, 0);
        for n in &self.cuantos[1..] {
            codigo |= b.uno()? ^ 1;
            if codigo < primero + n {
                return Ok(self.simbolos[i + codigo - primero] as usize);
            }
            i += n;
            primero = (primero + n) << 1;
            codigo <<= 1;
        }
        Err("código de PKWARE inválido".into())
    }
}
pub fn pkware(b: &[u8], max: usize) -> Res<Vec<u8>> {
    use std::sync::LazyLock;
    static T: LazyLock<[Canonico; 3]> = LazyLock::new(|| [LITERALES, LARGOS, DISTANCIAS].map(Canonico::nuevo));
    let (texto, dic) = (*b.first().ok_or("truncado")?, *b.get(1).ok_or("truncado")? as usize);
    if texto > 1 || !(4..=6).contains(&dic) {
        return Err("cabecera de PKWARE inválida".into());
    }
    let mut e = Bits { b: &b[2..], i: 0 };
    let mut o = vec![];
    // Sin marca de final se acepta lo que quepa: hay archivos que la omiten.
    while o.len() < max {
        if e.uno()? == 0 {
            o.push(if texto == 1 { T[0].lee(&mut e)? } else { e.n(8)? } as u8);
            continue;
        }
        let s = T[1].lee(&mut e)?;
        let n = BASE[s] + e.n(s.saturating_sub(7))?;
        if n == 519 {
            break;
        }
        let bajos = if n == 2 { 2 } else { dic };
        let d = (T[2].lee(&mut e)? << bajos) + e.n(bajos)? + 1;
        let i = o.len().checked_sub(d).ok_or("distancia de PKWARE fuera de los datos")?;
        for k in 0..n.min(max - o.len()) {
            o.push(o[i + k]);
        }
    }
    Ok(o)
}

// ------------------------------------------------------------------ Huffman

/// Frecuencia inicial de cada byte según la clase de datos: nueve tablas de 256.
const PESOS: &[u8; 9 * 256] = include_bytes!("pesos.bin");
const FIN: u16 = 256;
const NUEVO: u16 = 257;

#[derive(Clone, Copy, PartialEq)]
enum Nodo {
    Hoja(u16),
    /// Posición de su hijo menos pesado; el otro va justo delante.
    Rama(usize),
}
/// Árbol de Huffman adaptable. Las posiciones van de más a menos peso; al reordenar se cambia lo que hay en ellas.
struct Arbol {
    n: Vec<(u32, Nodo)>,
    padre: Vec<usize>,
    hoja: [usize; 258],
}
impl Arbol {
    fn nuevo(pesos: &[u8]) -> Self {
        // Lista por peso; cada elemento, con un nombre fijo mientras se mueve.
        let mut orden: Vec<usize> = vec![];
        let mut n: Vec<(u32, Nodo)> = vec![];
        let mete = |orden: &mut Vec<usize>, n: &mut Vec<(u32, Nodo)>, w: u32, x: Nodo| {
            // Detrás del último que pese lo mismo o más; el más pesado de todos, delante.
            let i = if orden.first().is_some_and(|p| w < n[*p].0) { orden.iter().rposition(|p| n[*p].0 >= w).map_or(0, |i| i + 1) } else { 0 };
            orden.insert(i, n.len());
            n.push((w, x));
        };
        for (i, w) in pesos.iter().enumerate().filter(|x| *x.1 != 0) {
            mete(&mut orden, &mut n, *w as u32, Nodo::Hoja(i as u16));
        }
        for v in [FIN, NUEVO] {
            orden.push(n.len());
            n.push((1, Nodo::Hoja(v)));
        }
        let mut quedan = orden.len();
        while quedan >= 2 {
            let (a, b) = (orden[quedan - 1], orden[quedan - 2]);
            let antes = orden.len();
            let w = n[a].0 + n[b].0;
            mete(&mut orden, &mut n, w, Nodo::Rama(a));
            // El nuevo siempre pesa más que sus hijos: entra delante de ellos.
            quedan = quedan - 2 + (orden.len() - antes);
        }
        let mut donde = vec![0; n.len()];
        orden.iter().enumerate().for_each(|(i, x)| donde[*x] = i);
        let mut t = Arbol { n: orden.iter().map(|x| match n[*x] { (w, Nodo::Rama(a)) => (w, Nodo::Rama(donde[a])), h => h }).collect(), padre: vec![usize::MAX; n.len()], hoja: [usize::MAX; 258] };
        (0..t.n.len()).for_each(|i| t.enlaza(i));
        t
    }
    /// Lo que hay en una posición sabe dónde está.
    fn enlaza(&mut self, i: usize) {
        match self.n[i].1 {
            Nodo::Hoja(v) => self.hoja[v as usize] = i,
            Nodo::Rama(a) => {
                self.padre[a] = i;
                self.padre[a - 1] = i;
            }
        }
    }
    fn sube(&mut self, mut i: usize) {
        while i != usize::MAX {
            let w = self.n[i].0;
            let mut j = i;
            while j > 0 && self.n[j - 1].0 <= w {
                j -= 1;
            }
            if i != j {
                (self.n[i].1, self.n[j].1) = (self.n[j].1, self.n[i].1);
                self.enlaza(i);
                self.enlaza(j);
            }
            self.n[j].0 += 1;
            i = self.padre[j];
        }
    }
    fn anade(&mut self, v: u16) -> Res<()> {
        let u = self.n.len() - 1;
        let (w, viejo) = self.n[u];
        if !matches!(viejo, Nodo::Hoja(_)) || self.n.len() > 1024 {
            return Err("árbol de Huffman inválido".into());
        }
        self.n.extend([(w, viejo), (0, Nodo::Hoja(v))]);
        self.padre.extend([u, u]);
        self.n[u].1 = Nodo::Rama(u + 2);
        self.enlaza(u + 1);
        self.enlaza(u + 2);
        self.sube(u + 2);
        Ok(())
    }
}
pub fn huffman(b: &[u8], max: usize) -> Res<Vec<u8>> {
    let clase = *b.first().ok_or("truncado")? as usize;
    let pesos = PESOS.as_chunks::<256>().0.get(clase & 15).ok_or("clase de datos de Huffman desconocida")?;
    let mut t = Arbol::nuevo(pesos);
    let mut e = Bits { b, i: 8 };
    let mut o = vec![];
    loop {
        let mut i = 0;
        let mut v = loop {
            match t.n[i].1 {
                Nodo::Hoja(v) => break v,
                Nodo::Rama(a) => i = a - e.uno()?,
            }
        };
        if v == FIN {
            break;
        }
        if v == NUEVO {
            v = e.n(8)? as u16;
            t.anade(v)?;
            if clase != 0 {
                t.sube(t.hoja[v as usize]);
            }
        }
        if o.len() >= max {
            break;
        }
        o.push(v as u8);
        if clase == 0 {
            t.sube(t.hoja[v as usize]);
        }
    }
    Ok(o)
}

// ------------------------------------------------------------------ sonido y ceros

const SALTO: [i32; 16] = [0, 4, 2, 6, 1, 5, 3, 7, 1, 5, 3, 7, 2, 4, 6, 8];
const PASO: [i32; 89] = [
    7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 25, 28, 31, 34, 37, 41, 45, 50, 55, 60, 66, 73, 80, 88, 97, 107, 118, 130, 143, 157, 173, 190, 209, 230, 253, 279, 307, 337, 371, 408, 449,
    494, 544, 598, 658, 724, 796, 876, 963, 1060, 1166, 1282, 1411, 1552, 1707, 1878, 2066, 2272, 2499, 2749, 3024, 3327, 3660, 4026, 4428, 4871, 5358, 5894, 6484, 7132, 7845, 8630, 9493,
    10442, 11487, 12635, 13899, 15289, 16818, 18500, 20350, 22385, 24623, 27086, 29794, 32767,
];
pub fn adpcm(b: &[u8], canales: usize, max: usize) -> Res<Vec<u8>> {
    let corre = *b.get(1).ok_or("truncado")? as u32;
    let mut o: Vec<u8> = Vec::with_capacity(max.min(b.len() * 2));
    let mut valor = [0i32; 2];
    let mut paso = [0x2c_i32; 2];
    for (c, v) in valor.iter_mut().enumerate().take(canales) {
        *v = le16(b, 2 + 2 * c)? as i16 as i32;
        o.extend((*v as i16).to_le_bytes());
    }
    let mut c = canales - 1;
    for x in &b[2 + 2 * canales..] {
        if o.len() + 2 > max {
            break;
        }
        c = (c + 1) % canales;
        match x {
            0x80 => paso[c] = (paso[c] - 1).max(0),
            0x81 => {
                paso[c] = (paso[c] + 8).min(88);
                // El siguiente sigue siendo de este canal.
                c = (c + 1) % canales;
                continue;
            }
            _ => {
                let p = PASO[paso[c] as usize];
                let d = p.checked_shr(corre).unwrap_or(0) + (0..6).filter(|k| x >> k & 1 != 0).map(|k| p >> k).sum::<i32>();
                valor[c] = (valor[c] + if x & 0x40 != 0 { -d } else { d }).clamp(-32768, 32767);
                paso[c] = (paso[c] + if x & 1 != 0 { SALTO[(x >> 1 & 15) as usize] } else { -1 }).clamp(0, 88);
            }
        }
        o.extend((valor[c] as i16).to_le_bytes());
    }
    Ok(o)
}
pub fn ceros(b: &[u8], max: usize) -> Res<Vec<u8>> {
    let total = be32(b, 0)? as usize;
    if total > max {
        return Err(TOPE.into());
    }
    let (mut o, mut i) = (vec![], 4);
    while let Some(x) = b.get(i).filter(|_| o.len() < total) {
        let n = (x & 0x7f) as usize;
        i += 1;
        if x & 0x80 != 0 {
            o.extend(tramo(b, i, n + 1)?);
            i += n + 1;
        } else {
            o.resize(o.len() + n + 3, 0);
        }
    }
    o.truncate(total);
    Ok(o)
}

/// Un sector con su primer byte, que dice qué compresiones lleva encima.
pub fn sector(b: &[u8], max: usize) -> Res<Vec<u8>> {
    let (m, d) = b.split_first().ok_or("sector vacío")?;
    // Este valor no es una suma de los demás.
    if *m == 0x12 {
        let p = *d.get(1).ok_or("truncado")? as u32;
        return lzma_crudo(tramo(d, 14, d.len().saturating_sub(14))?, max, (p % 9, p / 9 % 5, p / 45));
    }
    if m & 4 != 0 || *m == 0 {
        return Err(format!("compresión {m:#04x} desconocida"));
    }
    type Paso = fn(&[u8], usize) -> Res<Vec<u8>>;
    let pasos: [(u8, Paso); 7] = [(0x10, bzip2), (8, pkware), (2, zlib), (1, huffman), (0x80, |b, n| adpcm(b, 2, n)), (0x40, |b, n| adpcm(b, 1, n)), (0x20, ceros)];
    pasos.iter().filter(|p| m & p.0 != 0).try_fold(None, |v: Option<Vec<u8>>, p| p.1(v.as_deref().unwrap_or(d), max).map(Some)).map(Option::unwrap_or_default)
}
