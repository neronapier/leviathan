//! Sonido Bink Audio 2, el códec que usa Unreal 5 por omisión. Escrito a partir de la descripción pública de MultimediaWiki
//! (https://wiki.multimedia.cx/index.php/Bink_Audio) y midiendo el resultado contra los sonidos de partida; el envoltorio de
//! Unreal (cabecera, tablas de saltos y bloques) se dedujo de los archivos.
use crate::util::*;
use std::f64::consts::PI;

const CABECERA: &[u8] = b"ABEU";
const SALTOS: &[u8] = b"SEEK";
const BLOQUE: [u8; 2] = [0x99; 2];
/// Anchura de las bandas del oído, en hercios.
const CRITICAS: [usize; 25] = [100, 200, 300, 400, 510, 630, 770, 920, 1080, 1270, 1480, 1720, 2000, 2320, 2700, 3150, 3700, 4400, 5300, 6400, 7700, 9500, 12000, 15500, 24500];
const CARRERAS: [usize; 16] = [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 64];

/// Bits de cada bloque, del menos al más significativo.
struct Bits<'a> {
    b: &'a [u8],
    i: usize,
}
impl Bits<'_> {
    fn n(&mut self, n: usize) -> Res<u32> {
        let mut x = [0; 8];
        let r = self.b.get(self.i / 8..).unwrap_or_default();
        let k = r.len().min(8);
        x[..k].copy_from_slice(&r[..k]);
        let v = u64::from_le_bytes(x) >> (self.i % 8) & ((1 << n) - 1);
        self.i += n;
        if self.i > self.b.len() * 8 { Err("bloque de sonido truncado".into()) } else { Ok(v as u32) }
    }
    fn real(&mut self) -> Res<f64> {
        let (e, m) = (self.n(5)? as i32, self.n(23)? as f64);
        let v = m * 2f64.powi(e - 23);
        Ok(if self.n(1)? != 0 { -v } else { v })
    }
}
/// Transformada inversa del coseno: cada mitad se resuelve por su lado y se juntan sumando y restando.
struct Coseno {
    /// 1 / (2·cos) de cada tamaño, de mayor a menor.
    giros: Vec<Vec<f64>>,
}
impl Coseno {
    fn nuevo(n: usize) -> Self {
        let tamanos = std::iter::successors(Some(n), |n| Some(n / 2)).take_while(|n| *n > 1);
        Coseno { giros: tamanos.map(|n| (0..n / 2).map(|i| 0.5 / (PI * (i as f64 + 0.5) / n as f64).cos()).collect()).collect() }
    }
    /// Suma de x[k]·cos(π/n·(i+½)·k). `t` es sitio de trabajo del mismo largo.
    fn inversa(&self, x: &mut [f64], t: &mut [f64], nivel: usize) {
        let n = x.len();
        if n < 2 { return }
        let m = n / 2;
        let (pares, impares) = t.split_at_mut(m);
        for k in 0..m {
            pares[k] = x[2 * k];
            impares[k] = if k == 0 { x[1] } else { x[2 * k + 1] + x[2 * k - 1] };
        }
        let (a, b) = x.split_at_mut(m);
        self.inversa(pares, a, nivel + 1);
        self.inversa(impares, b, nivel + 1);
        for (i, g) in self.giros[nivel].iter().enumerate() {
            let (p, q) = (pares[i], impares[i] * g);
            // `a` y `b` son las dos mitades de `x`.
            a[i] = p + q;
            b[m - 1 - i] = p - q;
        }
    }
}
struct Descodificador {
    canales: usize,
    largo: usize,
    bandas: Vec<usize>,
    pasos: Vec<f64>,
    coseno: Coseno,
    /// Final del bloque anterior de cada canal, que se funde con el principio del siguiente.
    cola: Option<Vec<Vec<f64>>>,
}
impl Descodificador {
    fn nuevo(canales: usize, hz: usize) -> Self {
        let largo = match hz { 44100.. => 2048, 22050.. => 1024, _ => 512 };
        let mitad = hz.div_ceil(2);
        let n = CRITICAS.iter().take_while(|c| **c < mitad).count() + 1;
        let mut bandas = vec![2];
        bandas.extend(CRITICAS.iter().take(n - 1).map(|c| (c * largo / mitad) & !1));
        bandas.push(largo);
        // La suma de la transformada lleva 2/n, y los datos van escalados por √n.
        let escala = 2.0 / (largo as f64).sqrt();
        Descodificador { canales, largo, bandas, pasos: (0..96).map(|k| 10f64.powf(k as f64 * 0.0664) * escala).collect(), coseno: Coseno::nuevo(largo), cola: None }
    }
    fn solape(&self) -> usize {
        self.largo / 16
    }
    fn canal(&self, b: &mut Bits) -> Res<Vec<f64>> {
        let n = self.largo;
        let mut x = vec![0.0; n];
        // Los dos primeros van en coma flotante.
        x[0] = b.real()? * self.pasos[0];
        x[1] = b.real()? * self.pasos[0];
        let q = (1..self.bandas.len()).map(|_| Ok(self.pasos[(b.n(7)? as usize).min(95)])).collect::<Res<Vec<_>>>()?;
        let (mut i, mut banda) = (2, 0);
        while i < n {
            let k = if b.n(1)? != 0 { CARRERAS[b.n(4)? as usize] } else { 1 };
            let f = (i + 8 * k).min(n);
            let ancho = b.n(4)? as usize;
            if ancho > 0 {
                for v in &mut x[i..f] { *v = b.n(ancho)? as f64 }
                for (j, v) in x[i..f].iter_mut().enumerate() {
                    while banda + 1 < q.len() && i + j >= self.bandas[banda + 1] { banda += 1 }
                    if *v != 0.0 {
                        *v *= q[banda];
                        if b.n(1)? != 0 { *v = -*v }
                    }
                }
            }
            i = f;
        }
        let mut t = vec![0.0; n];
        self.coseno.inversa(&mut x, &mut t, 0);
        Ok(x)
    }
    /// Añade a `o` las muestras de un bloque, con los canales entrelazados.
    fn bloque(&mut self, d: &[u8], o: &mut Vec<i16>) -> Res<()> {
        let mut b = Bits { b: d, i: 0 };
        if b.n(2)? != 0 { return Err("bloque de sonido de una variante desconocida".into()) }
        let mut x = (0..self.canales).map(|_| self.canal(&mut b)).collect::<Res<Vec<_>>>()?;
        // Lo que sobra es solo relleno: si no, se ha leído mal y saldría ruido.
        if d.len() * 8 - b.i >= 64 { return Err("el bloque de sonido no cuadra".into()) }
        let (s, n) = (self.solape(), self.largo - self.solape());
        if let Some(c) = &self.cola {
            for (x, c) in x.iter_mut().zip(c) {
                for (i, (v, c)) in x.iter_mut().zip(c).enumerate() { *v = (c * (s - i) as f64 + *v * i as f64) / s as f64 }
            }
        }
        for i in 0..n { o.extend(x.iter().map(|x| x[i].round() as i16)) }
        self.cola = Some(x.into_iter().map(|mut x| x.split_off(n)).collect());
        Ok(())
    }
}
/// El sonido en WAV de 16 bits. `None` si no es Bink. `propio` son los datos del objeto y `fuera` los que van en otro archivo.
pub fn wav(propio: &[u8], fuera: impl FnOnce() -> Option<Vec<u8>>) -> Option<Res<Vec<u8>>> {
    let i = memchr::memmem::find(propio, CABECERA)?;
    Some(protegido(|| {
        let mut l = Lector::nuevo(&propio[i..], false);
        l.bytes(4)?;
        let (version, canales) = (l.u8()?, l.u8()? as usize);
        l.u16()?;
        let (hz, muestras) = (l.u32()? as usize, l.u32()? as usize);
        if version != 1 || !(1..=2).contains(&canales) || !(1000..=192_000).contains(&hz) {
            return Err(format!("Bink Audio de versión {version} y {canales} canales sin conversión"));
        }
        // Las primeras partes pueden ir con el objeto; el resto, siempre fuera.
        let aqui = memchr::memmem::find(&propio[i + 28..], SALTOS).map_or(&[][..], |k| &propio[i + 28 + k..]);
        let fuera = fuera().unwrap_or_default();
        let mut d = Descodificador::nuevo(canales, hz);
        let mut o = vec![];
        for b in [aqui, &fuera] {
            partes(b, &mut d, muestras.saturating_mul(canales), &mut o)?;
        }
        if o.len() < muestras.saturating_mul(canales) {
            return Err(if o.is_empty() { "sus datos no están en el juego".into() } else { "le faltan datos".into() });
        }
        o.truncate(muestras * canales);
        let bytes = u32::try_from(o.len() * 2).ok().filter(|n| *n < u32::MAX - 36).ok_or("sonido demasiado largo")?;
        let mut v = Vec::with_capacity(44 + bytes as usize);
        v.extend(b"RIFF");
        v.extend((36 + bytes).to_le_bytes());
        v.extend(b"WAVEfmt \x10\0\0\0\x01\0");
        v.extend((canales as u16).to_le_bytes());
        v.extend((hz as u32).to_le_bytes());
        v.extend(((hz * canales * 2) as u32).to_le_bytes());
        v.extend((canales as u16 * 2).to_le_bytes());
        v.extend(16u16.to_le_bytes());
        v.extend(b"data");
        v.extend(bytes.to_le_bytes());
        o.iter().for_each(|x| v.extend(x.to_le_bytes()));
        Ok(v)
    }))
}
/// Cada parte empieza por una tabla para saltar y sigue con sus bloques. Se para en lo que no conoce.
fn partes(b: &[u8], d: &mut Descodificador, tope: usize, o: &mut Vec<i16>) -> Res<()> {
    let mut l = Lector::nuevo(b, false);
    while o.len() < tope && l.queda() > 4 {
        let r = &b[l.i..];
        if r.starts_with(SALTOS) {
            // Marca, un byte, muestras por entrada, dos sin uso y cuántas entradas de 16 bits hay.
            l.bytes(11)?;
            let n = l.cuenta(2)?;
            l.bytes(2 * n)?;
        } else if r.starts_with(CABECERA) {
            l.bytes(24)?;
            let n = l.u16()? as usize;
            l.bytes(2 + 2 * n)?;
        } else if r.starts_with(&BLOQUE) {
            l.bytes(2)?;
            let (mut n, mut valen) = (l.u16()? as usize, usize::MAX);
            // El último dice cuántas de sus muestras valen.
            if n == 0xffff { (n, valen) = (l.u16()? as usize, l.u16()? as usize) }
            let antes = o.len();
            d.bloque(l.bytes(n)?, o)?;
            o.truncate(valen.saturating_mul(d.canales).saturating_add(antes).min(o.len()));
        } else {
            break;
        }
    }
    Ok(())
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn coseno() {
        let n = 16;
        let x: Vec<f64> = (0..n).map(|k| ((k * k * 7) % 11) as f64 - 5.0).collect();
        let mut r = x.clone();
        Coseno::nuevo(n).inversa(&mut r, &mut vec![0.0; n], 0);
        for (i, r) in r.iter().enumerate() {
            let e: f64 = x.iter().enumerate().map(|(k, x)| x * (PI / n as f64 * (i as f64 + 0.5) * k as f64).cos()).sum();
            assert!((e - r).abs() < 1e-9, "{i}: {e} {r}");
        }
    }
}
