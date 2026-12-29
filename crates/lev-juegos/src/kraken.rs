//! Descompresor propio de Kraken, el método de la familia Oodle que usa Unreal por omisión.
//! Un flujo son bloques de 256 KB, cada uno con trozos de 128 KB; un trozo son literales, órdenes,
//! distancias y largos, cada lista codificada aparte. Lo que no se admite se dice con su nombre.
use crate::util::*;

const TROZO: usize = 0x20000;
/// Bits de la tabla de Huffman: ningún código es más largo.
const LARGO: u32 = 11;

/// Bits de mayor a menor. Para leer hacia atrás se le da la lista de bytes del revés.
struct Bits<'a> {
    b: &'a [u8],
    p: usize,
}
impl Bits<'_> {
    /// Los 32 bits siguientes, con ceros detrás del final.
    fn mira(&self) -> u32 {
        let i = self.p / 8;
        let x = match self.b.get(i..i + 8) {
            Some(x) => u64::from_be_bytes([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]]),
            None => (0..8).fold(0, |n, k| n << 8 | *self.b.get(i + k).unwrap_or(&0) as u64),
        };
        (x << (self.p % 8) >> 32) as u32
    }
    fn lee(&mut self, n: u32) -> u32 {
        let x = if n == 0 { 0 } else { self.mira() >> (32 - n) };
        self.p += n as usize;
        x
    }
    /// Ceros antes del siguiente uno, que también se consume.
    fn ceros(&mut self) -> Res<u32> {
        let mut n = 0;
        loop {
            let z = self.mira().leading_zeros();
            n += z;
            self.p += z as usize;
            if z < 32 {
                self.p += 1;
                return Ok(n);
            }
            if self.p > self.b.len() * 8 {
                return Err(mal("bits"));
            }
        }
    }
    fn bytes(&self) -> usize {
        self.p.div_ceil(8)
    }
}
fn mal(q: &str) -> String {
    format!("Kraken dañado: {q}")
}
fn sin(q: &str) -> String {
    format!("Kraken: {q} sin soporte")
}
fn be24(b: &[u8]) -> Res<usize> {
    tramo(b, 0, 3).map(|x| (x[0] as usize) << 16 | (x[1] as usize) << 8 | x[2] as usize)
}

/// Descomprime `b`, que debe dar exactamente `largo` bytes.
pub fn abre(b: &[u8], largo: usize) -> Res<Vec<u8>> {
    // El máximo es un bloque de 256 KB por cada 6 bytes.
    if largo > TOPE || largo.div_ceil(2 * TROZO).saturating_mul(6) > b.len().saturating_add(6) {
        return Err("tamaño descomprimido imposible".into());
    }
    let mut o = Vec::with_capacity(largo);
    let mut b = b;
    while o.len() < largo {
        let n = (largo - o.len()).min(2 * TROZO);
        let c = tramo(b, 0, 2)?;
        if c[0] & 15 != 12 || c[0] & 0x30 != 0 {
            return Err(mal("cabecera"));
        }
        b = &b[2..];
        if c[0] & 0x40 != 0 {
            o.extend(tramo(b, 0, n)?);
            b = &b[n..];
            continue;
        }
        match c[1] & 0x7f {
            6 => {}
            5 => return Err(sin("variante LZNA")),
            10 => return Err(sin("variante Mermaid o Selkie")),
            11 => return Err(sin("variante BitKnit")),
            12 => return Err(sin("variante Leviathan")),
            _ => return Err(mal("variante")),
        }
        let w = be24(b)?;
        b = &b[3..];
        let k = w & 0x3ffff;
        if k == 0x3ffff {
            if w >> 18 & 1 == 0 {
                return Err(mal("tamaño del bloque"));
            }
            let x = *b.first().ok_or_else(|| mal("final"))?;
            o.resize(o.len() + n, x);
            b = &b[1..];
            continue;
        }
        if c[1] & 0x80 != 0 {
            // Suma de comprobación del bloque.
            b = b.get(3..).ok_or_else(|| mal("final"))?;
        }
        let d = tramo(b, 0, k + 1)?;
        b = &b[k + 1..];
        if d.len() == n {
            o.extend(d);
        } else {
            bloque(d, n, &mut o)?;
        }
    }
    Ok(o)
}
fn bloque(mut b: &[u8], mut n: usize, o: &mut Vec<u8>) -> Res<()> {
    while n > 0 {
        let t = n.min(TROZO);
        let w = be24(b)?;
        if w >> 23 == 0 {
            let (v, k) = lista(b, t, 0)?;
            if v.len() != t {
                return Err(mal("tamaño del trozo"));
            }
            o.extend(v);
            b = &b[k..];
        } else {
            let (k, modo) = (w & 0x7ffff, w >> 19 & 15);
            let d = tramo(b, 3, k)?;
            b = &b[3 + k..];
            if k == t && modo == 0 {
                o.extend(d);
            } else if k < t && modo < 2 {
                trozo(d, t, modo == 0, o)?;
            } else {
                return Err(mal("modo del trozo"));
            }
        }
        n -= t;
    }
    Ok(())
}
/// Literales y repeticiones. Con `resta`, cada literal es la diferencia con el byte de la última distancia.
fn trozo(mut b: &[u8], n: usize, resta: bool, o: &mut Vec<u8>) -> Res<()> {
    let fin = o.len() + n;
    if o.is_empty() {
        // El principio del flujo va sin comprimir.
        o.extend(tramo(b, 0, 8)?);
        b = &b[8..];
        if o.len() > fin {
            return Err(mal("principio"));
        }
    }
    let mut toma = |max: usize| -> Res<Vec<u8>> {
        let (v, k) = lista(b, max, 0)?;
        b = &b[k..];
        Ok(v)
    };
    let (lits, cmds) = (toma(n)?, toma(n)?);
    // Las distancias pueden ir partidas en dos listas, con una escala.
    let escala = b.first().filter(|x| **x & 0x80 != 0).map(|x| *x as i64 - 127);
    if escala.is_some() {
        b = &b[1..];
    }
    let mut toma = |max: usize| -> Res<Vec<u8>> {
        let (v, k) = lista(b, max, 0)?;
        b = &b[k..];
        Ok(v)
    };
    let dists = toma(cmds.len())?;
    let bajos = match escala { Some(e) if e != 1 => toma(cmds.len())?, _ => vec![] };
    if !bajos.is_empty() && bajos.len() != dists.len() || matches!(escala, Some(e) if e != 1) && bajos.len() != dists.len() {
        return Err(mal("distancias"));
    }
    let largos = toma(n / 4)?;
    let (dists, largos) = numeros(b, &dists, &bajos, escala, &largos)?;
    let (mut lit, mut dist, mut larg) = (&lits[..], dists.iter(), largos.iter());
    let mut ultimas = [8usize; 3];
    for c in cmds {
        let mut k = (c & 3) as usize;
        if k == 3 {
            k = *larg.next().ok_or_else(|| mal("largos"))?;
        }
        literales(&mut lit, k, ultimas[0], resta, fin, o)?;
        let q = (c >> 6) as usize;
        let d = if q == 3 { *dist.next().ok_or_else(|| mal("distancias"))? } else { ultimas[q] };
        ultimas.copy_within(0..q.min(2), 1);
        ultimas[0] = d;
        let mut k = (c >> 2 & 15) as usize + 2;
        if k == 17 {
            k = 14 + *larg.next().ok_or_else(|| mal("largos"))?;
        }
        if d > o.len() || k > fin - o.len() {
            return Err(mal("repetición fuera de sitio"));
        }
        let i = o.len() - d;
        if k <= d {
            o.extend_from_within(i..i + k);
        } else {
            for j in i..i + k {
                o.push(o[j]);
            }
        }
    }
    let k = fin - o.len();
    literales(&mut lit, k, ultimas[0], resta, fin, o)?;
    if !lit.is_empty() || larg.next().is_some() || dist.next().is_some() { Err(mal("sobran datos")) } else { Ok(()) }
}
fn literales(lit: &mut &[u8], k: usize, d: usize, resta: bool, fin: usize, o: &mut Vec<u8>) -> Res<()> {
    let v = tramo(lit, 0, k)?;
    *lit = &lit[k..];
    if k > fin - o.len() || resta && k > 0 && d > o.len() {
        return Err(mal("literales"));
    }
    if resta {
        for x in v {
            o.push(x.wrapping_add(o[o.len() - d]));
        }
    } else {
        o.extend(v);
    }
    Ok(())
}
/// Distancias y largos completos: sus bits de más se reparten entre el principio y el final de `b`, alternándose.
fn numeros(b: &[u8], dists: &[u8], bajos: &[u8], escala: Option<i64>, largos: &[u8]) -> Res<(Vec<usize>, Vec<usize>)> {
    let atras: Vec<u8> = b.iter().rev().copied().collect();
    let mut r = [Bits { b, p: 0 }, Bits { b: &atras, p: 0 }];
    // Cuántos largos no caben en un byte.
    let z = r[1].ceros()?;
    if z > 18 {
        return Err(mal("largos"));
    }
    let grandes = ((1 << z) | r[1].lee(z)) as usize - 1;
    let mut d = Vec::with_capacity(dists.len());
    for (i, v) in dists.iter().enumerate() {
        let r = &mut r[i % 2];
        let v = *v as u32;
        d.push(match escala {
            None if v < 0xf0 => {
                let n = (v >> 4) + 4;
                ((1usize << n | r.lee(n) as usize) << 4) + (v & 15) as usize - 248
            }
            None => {
                let n = v - 0xf0 + 4;
                ((1usize << n | r.lee(n) as usize) << 12) + r.lee(12) as usize + 8_322_816
            }
            Some(e) => {
                let n = v >> 3;
                if n > 26 {
                    return Err(mal("distancias"));
                }
                let x = ((8 + (v as i64 & 7)) << n | r.lee(n) as i64) - 8;
                let x = if e == 1 { x } else { e * x + bajos[i] as i64 };
                usize::try_from(x).ok().filter(|x| *x > 0).ok_or_else(|| mal("distancias"))?
            }
        });
    }
    if grandes > largos.len() {
        return Err(mal("largos"));
    }
    let mut g = Vec::with_capacity(grandes);
    for i in 0..grandes {
        let r = &mut r[i % 2];
        let n = r.ceros()?;
        if n > 12 {
            return Err(mal("largos"));
        }
        g.push(((1 << (n + 6)) | r.lee(n + 6)) as usize - 64);
    }
    if r[0].bytes() + r[1].bytes() != b.len() {
        return Err(mal("bits de distancias y largos"));
    }
    let mut g = g.into_iter();
    let l = largos.iter().map(|v| Ok(3 + *v as usize + if *v == 255 { g.next().ok_or_else(|| mal("largos"))? } else { 0 })).collect::<Res<Vec<_>>>()?;
    if g.next().is_some() { Err(mal("largos")) } else { Ok((d, l)) }
}

/// Una lista de bytes codificada y cuánto ocupa.
fn lista(b: &[u8], max: usize, hondo: usize) -> Res<(Vec<u8>, usize)> {
    if hondo > 8 {
        return Err(mal("listas demasiado anidadas"));
    }
    let x = tramo(b, 0, 2)?;
    let (corta, tipo) = (x[0] & 0x80 != 0, x[0] >> 4 & 7);
    if tipo == 0 {
        let (i, n) = if corta { (2, (x[0] as usize & 15) << 8 | x[1] as usize) } else { (3, be24(b)? & 0xfffff) };
        if n > max {
            return Err(mal("tamaño de una lista"));
        }
        return Ok((tramo(b, i, n)?.to_vec(), i + n));
    }
    let (i, n, k) = if corta {
        let w = be24(b)?;
        (3, (w & 0x3ff) + (w >> 10 & 0x3ff) + 1, w & 0x3ff)
    } else {
        let w = (be24(b)? << 16) | tramo(b, 3, 2).map(|x| (x[0] as usize) << 8 | x[1] as usize)?;
        (5, (w >> 18 & 0x3ffff) + 1, w & 0x3ffff)
    };
    if n > max || k >= n {
        return Err(mal("tamaño de una lista"));
    }
    let d = tramo(b, i, k)?;
    let v = match tipo {
        2 | 4 => huffman(d, n, tipo == 4)?,
        3 => repetidos(d, n, hondo)?,
        1 => return Err(sin("lista tANS")),
        5 => varias(d, n, hondo)?,
        _ => return Err(mal("tipo de lista")),
    };
    Ok((v, i + k))
}
/// Una lista hecha de otras: seguidas, o repartidas en intervalos que van tomando de cada una.
fn varias(b: &[u8], n: usize, hondo: usize) -> Res<Vec<u8>> {
    let q = || mal("lista múltiple");
    let c = *b.first().ok_or_else(q)?;
    let mut b = &b[1..];
    let toma = |b: &mut &[u8], max: usize| -> Res<Vec<u8>> {
        let (v, k) = lista(b, max, hondo + 1)?;
        *b = &b[k..];
        Ok(v)
    };
    let mut o = Vec::with_capacity(n);
    let cuantas = c as usize & 0x3f;
    if c & 0x80 == 0 || cuantas == 0 {
        for _ in 0..if c & 0x80 == 0 { c as usize } else { 1 } {
            o.extend(toma(&mut b, n - o.len())?);
        }
        return if o.len() == n && b.is_empty() { Ok(o) } else { Err(q()) };
    }
    let mut queda = n;
    let mut fuentes = vec![];
    for _ in 0..cuantas {
        let v = toma(&mut b, queda)?;
        queda -= v.len();
        fuentes.push(v);
    }
    let x = tramo(b, 0, 2)?;
    let x = x[0] as usize | (x[1] as usize) << 8;
    b = &b[2..];
    // De qué lista sale cada intervalo (0 termina) y cuántos bits tiene su largo.
    let mut de = toma(&mut b, n + 1)?;
    let juntos = x & 0x8000 != 0;
    let bits = if juntos {
        let v = de.iter().map(|x| x >> 4).collect();
        de.iter_mut().for_each(|x| *x &= 15);
        v
    } else {
        toma(&mut b, de.len())?
    };
    let k = x & 0x3fff;
    if queda != 0 || b.len() != k || de.pop() != Some(0) || bits.len() != de.len() + juntos as usize || bits.iter().any(|x| *x > 16) {
        return Err(q());
    }
    let atras: Vec<u8> = b.iter().rev().copied().collect();
    let mut r = [Bits { b, p: 0 }, Bits { b: &atras, p: 0 }];
    let mut usados = vec![0; cuantas];
    for (i, (f, l)) in de.iter().zip(&bits).enumerate() {
        let k = 1 << l | r[i % 2].lee(*l as u32) as usize;
        let f = (*f as usize).checked_sub(1).filter(|f| *f < cuantas).ok_or_else(q)?;
        o.extend(tramo(&fuentes[f], usados[f], k)?);
        usados[f] += k;
    }
    if o.len() == n { Ok(o) } else { Err(q()) }
}
fn repetidos(b: &[u8], n: usize, hondo: usize) -> Res<Vec<u8>> {
    let x = *b.first().ok_or_else(|| mal("lista vacía"))?;
    if b.len() == 1 {
        return Ok(vec![x; n]);
    }
    let propia;
    let (mut lit, ord, junto) = if x == 0 { (&b[1..], &b[1..], true) } else {
        let (v, k) = lista(b, n, hondo + 1)?;
        propia = v;
        (&propia[..], &b[k..], false)
    };
    let (mut o, mut f, mut relleno) = (Vec::with_capacity(n), ord.len(), 0);
    let mut usados = 0;
    let todos = ord.len();
    while f > 0 && !(junto && usados >= f) {
        f -= 1;
        let c = ord[f] as usize;
        let mut otro = || -> Res<usize> {
            f = f.checked_sub(1).ok_or_else(|| mal("repeticiones"))?;
            Ok(c << 8 | ord[f] as usize)
        };
        let (copia, llena) = match c {
            0x30.. => (15 - (c & 15), c >> 4),
            0x10.. => { let v = otro()? - 0x1000; (v & 63, v >> 6) }
            9.. => (0, (otro()? - 0x900 + 1) * 128),
            2.. => ((otro()? - 0x200 + 1) * 64, 0),
            1 => {
                relleno = *lit.first().ok_or_else(|| mal("repeticiones"))?;
                lit = &lit[1..];
                usados += 1;
                (0, 0)
            }
            _ => (15, 0),
        };
        if copia + llena > n - o.len() {
            return Err(mal("repeticiones"));
        }
        o.extend(tramo(lit, 0, copia)?);
        lit = &lit[copia..];
        usados += copia;
        o.resize(o.len() + llena, relleno);
    }
    let bien = if junto { usados == f && usados <= todos } else { lit.is_empty() };
    if o.len() != n || !bien { Err(mal("repeticiones")) } else { Ok(o) }
}

fn huffman(b: &[u8], n: usize, doble: bool) -> Res<Vec<u8>> {
    let mut r = Bits { b, p: 0 };
    let largos = if r.lee(1) == 0 { largos_viejos(&mut r)? } else if r.lee(1) == 0 { largos_nuevos(&mut r)? } else { return Err(mal("tabla de Huffman")) };
    let b = b.get(r.bytes()..).ok_or_else(|| mal("tabla de Huffman"))?;
    if let [(s, _)] = largos[..] {
        return if b.is_empty() { Ok(vec![s; n]) } else { Err(mal("sobran datos")) };
    }
    let t = tabla(&largos)?;
    let mut o = vec![0; n];
    if doble {
        let m = tramo(b, 0, 3)?;
        let k = m[0] as usize | (m[1] as usize) << 8 | (m[2] as usize) << 16;
        let (a, z) = o.split_at_mut(n.div_ceil(2));
        tres(tramo(b, 3, k)?, &t, a)?;
        tres(&b[3 + k..], &t, z)?;
    } else {
        tres(b, &t, &mut o)?;
    }
    Ok(o)
}
/// Símbolos en uso, en orden, con el largo de su código.
type Largos = Vec<(u8, u32)>;
/// La entrada de cada ventana de 11 bits, con los bits del revés: símbolo y largo.
fn tabla(v: &Largos) -> Res<Vec<(u8, u8)>> {
    let mut v: Vec<_> = v.iter().map(|(s, l)| (*l, *s)).collect();
    v.sort_unstable();
    let total = 1u32 << LARGO;
    let mut t = vec![(0, 0); total as usize];
    let mut c = 0;
    for (l, s) in v {
        let paso = total >> l;
        if c + paso > total {
            return Err(mal("tabla de Huffman"));
        }
        for x in c..c + paso {
            t[(x.reverse_bits() >> (32 - LARGO)) as usize] = (s, l as u8);
        }
        c += paso;
    }
    if c != total { Err(mal("tabla de Huffman")) } else { Ok(t) }
}
/// Tres flujos intercalados; el segundo se lee desde el final.
fn tres(b: &[u8], t: &[(u8, u8)], o: &mut [u8]) -> Res<()> {
    let k = tramo(b, 0, 2).map(|x| x[0] as usize | (x[1] as usize) << 8)?;
    let (a, resto) = (tramo(b, 2, k)?, &b[2 + k..]);
    let atras: Vec<u8> = resto.iter().rev().copied().collect();
    let v = [a, &atras, resto];
    let mut usados = [0; 3];
    for (s, b) in v.iter().enumerate() {
        // Bits de menor a mayor; detrás del final hay ceros.
        let (mut x, mut n, mut i) = (0u64, 0u32, 0usize);
        for p in o.iter_mut().skip(s).step_by(3) {
            if n < LARGO {
                match b.get(i..i + 4) {
                    Some(y) => {
                        x |= (u32::from_le_bytes([y[0], y[1], y[2], y[3]]) as u64) << n;
                        (n, i) = (n + 32, i + 4);
                    }
                    None => {
                        x |= (*b.get(i).unwrap_or(&0) as u64) << n;
                        x |= (*b.get(i + 1).unwrap_or(&0) as u64) << (n + 8);
                        (n, i) = (n + 16, i + 2);
                    }
                }
            }
            let (y, l) = t[x as usize & ((1 << LARGO) - 1)];
            *p = y;
            x >>= l;
            n -= l as u32;
        }
        usados[s] = i - n as usize / 8;
    }
    if usados[0] != a.len() || usados[1] + usados[2] != resto.len() { Err(mal("flujos de Huffman")) } else { Ok(()) }
}
/// Paso con signo: los pares suben y los impares bajan.
fn paso(v: u32) -> i32 {
    if v & 1 == 0 { (v >> 1) as i32 } else { -((v >> 1) as i32) - 1 }
}
fn largos_nuevos(r: &mut Bits) -> Res<Largos> {
    let k = r.lee(2);
    let n = r.lee(8) as usize + 1;
    let tramos = if n == 256 { 0 } else {
        let c = 2 * n.min(257 - n) as u32;
        let w = 32 - (c - 1).leading_zeros();
        let cortos = (1 << w) - c;
        let x = r.lee(w - 1);
        if x < cortos { x } else { (x << 1 | r.lee(1)) - cortos }
    } as usize;
    let un = (0..n + tramos).map(|_| r.ceros()).collect::<Res<Vec<_>>>()?;
    let mut media = 30i32;
    let mut largos = Vec::with_capacity(n);
    for u in &un[..n] {
        if *u > 64 {
            return Err(mal("tabla de Huffman"));
        }
        let p = paso(u << k | r.lee(k));
        let l = p + (media >> 2) + 1;
        media += p;
        largos.push(u32::try_from(l).ok().filter(|l| (1..=LARGO).contains(l)).ok_or_else(|| mal("tabla de Huffman"))?);
    }
    let (mut s, mut v, mut salta) = (0usize, Largos::new(), tramos % 2 == 1);
    let mut l = largos.into_iter();
    let mut usa = |s: &mut usize, k: usize, v: &mut Largos| -> Res<()> {
        for _ in 0..k {
            let l = l.next().ok_or_else(|| mal("tabla de Huffman"))?;
            v.push((u8::try_from(*s).map_err(|_| mal("tabla de Huffman"))?, l));
            *s += 1;
        }
        Ok(())
    };
    for u in &un[n..] {
        if *u > 8 {
            return Err(mal("tabla de Huffman"));
        }
        if salta {
            s += ((1 << (u + 1)) | r.lee(u + 1)) as usize - 1;
        } else {
            usa(&mut s, ((1 << u) | r.lee(*u)) as usize, &mut v)?;
        }
        salta = !salta;
    }
    let faltan = n.checked_sub(v.len()).ok_or_else(|| mal("tabla de Huffman"))?;
    usa(&mut s, faltan, &mut v)?;
    Ok(v)
}
fn largos_viejos(r: &mut Bits) -> Res<Largos> {
    let mut v = Largos::new();
    if r.lee(1) == 0 {
        // Pocos símbolos, uno a uno.
        let n = r.lee(8);
        if n == 1 {
            return Ok(vec![(r.lee(8) as u8, 0)]);
        }
        let k = r.lee(3);
        if n == 0 || k > 4 {
            return Err(mal("tabla de Huffman"));
        }
        for _ in 0..n {
            v.push((r.lee(8) as u8, r.lee(k) + 1));
        }
    } else {
        // Rachas de símbolos sin usar y usados, con los largos como diferencias.
        let k = r.lee(2);
        let mut usa = r.lee(1) == 1;
        let (mut s, mut media) = (0u32, 32i32);
        while s < 256 {
            let z = r.ceros()?;
            if z > 7 {
                return Err(mal("tabla de Huffman"));
            }
            let n = ((1 << (z + 1)) | r.lee(z + 1)) - 1;
            if s + n > 256 {
                return Err(mal("tabla de Huffman"));
            }
            if usa {
                for _ in 0..n {
                    let z = r.ceros()?;
                    if z > 20 {
                        return Err(mal("tabla de Huffman"));
                    }
                    let l = paso(z << k | r.lee(k)) + ((media + 2) >> 2);
                    media = l + ((3 * media + 2) >> 2);
                    v.push((s as u8, u32::try_from(l).ok().filter(|l| *l > 0).ok_or_else(|| mal("tabla de Huffman"))?));
                    s += 1;
                }
            } else {
                s += n;
            }
            usa = !usa;
        }
    }
    if v.len() < 2 || v.iter().any(|x| x.1 > LARGO) { Err(mal("tabla de Huffman")) } else { Ok(v) }
}
