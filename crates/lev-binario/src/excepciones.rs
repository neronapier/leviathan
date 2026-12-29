//! Datos de excepciones: `.eh_frame`, `.gcc_except_table`, `.pdata` y `.xdata`.

use crate::carga::{Carga, Rango};
use crate::lectura::{sleb, uleb};
use crate::modelo::*;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

#[derive(Clone, Default)]
struct Cie {
    con_datos: bool,
    cod_dir: u8,
    cod_lsda: u8,
    personalidad: Option<u64>,
    /// Marco de señal: la FDE empieza un byte antes de la función.
    senal: bool,
}

struct Lector<'a> {
    b: &'a [u8],
    base: u64,
    ancho: usize,
}

impl Lector<'_> {
    /// Puntero codificado con `DW_EH_PE_*`. `Some(None)` si vale cero o se omite.
    fn puntero(&self, bin: &Binario, p: &mut usize, cod: u8, func: u64) -> Option<Option<u64>> {
        if cod == 0xff {
            return Some(None);
        }
        let aqui = self.base.wrapping_add(*p as u64);
        let mut fijo = |n: usize, signo: bool| {
            let t = self.b.get(*p..*p + n)?;
            *p += n;
            let suma = |v: u64, b: &u8| v << 8 | u64::from(*b);
            let v = if bin.mayor { t.iter().fold(0, suma) } else { t.iter().rev().fold(0, suma) };
            let q = 64 - 8 * n as u32;
            Some(if signo { ((v << q) as i64 >> q) as u64 } else { v })
        };
        let v = match cod & 15 {
            0 => fijo(self.ancho, false)?,
            1 => uleb(self.b, p)?,
            2 => fijo(2, false)?,
            3 => fijo(4, false)?,
            4 | 12 => fijo(8, false)?,
            9 => sleb(self.b, p)? as u64,
            10 => fijo(2, true)?,
            11 => fijo(4, true)?,
            _ => return None,
        };
        if v == 0 {
            return Some(None);
        }
        let mut v = match cod & 0x70 {
            0 => v,
            0x10 => v.wrapping_add(aqui),
            0x40 => v.wrapping_add(func),
            _ => return None,
        };
        if self.ancho == 4 {
            v &= 0xffff_ffff;
        }
        if cod & 0x80 != 0 {
            return Some(bin.puntero(v).filter(|v| *v != 0));
        }
        Some(Some(v))
    }
}

/// Lee todas las secciones `.eh_frame` y las LSDA que citan.
pub fn eh_frame(c: &mut Carga) {
    let mut lsdas = vec![];
    for (dir, tam) in std::mem::take(&mut c.eh_frame) {
        let Some(b) = c.bin.desde(dir) else { continue };
        let b = &b[..b.len().min(tam as usize)];
        let l = Lector { b, base: dir, ancho: c.bin.arquitectura.bytes_puntero() };
        let o = c.bin.orden();
        let (mut p, mut cies, mut rangos, mut pers) = (0usize, FxHashMap::<usize, Option<Cie>>::default(), vec![], vec![]);
        let mut malas = 0;
        while let Some(largo) = o.u32(b, p) {
            let (ini, largo) = match largo {
                0 => {
                    // Un terminador interno aparece al juntar objetos; al final solo queda relleno.
                    p += 4;
                    continue;
                }
                0xffff_ffff => (p + 12, o.u64(b, p + 4).unwrap_or(u64::MAX)),
                n => (p + 4, n.into()),
            };
            let Some(fin) = usize::try_from(largo).ok().and_then(|n| ini.checked_add(n)).filter(|f| *f <= b.len()) else {
                malas += 1;
                break;
            };
            if let Some(id) = o.u32(b, ini).filter(|i| *i != 0)
                && let Some(pos) = ini.checked_sub(id as usize)
            {
                let cie = cies.entry(pos).or_insert_with(|| leer_cie(&l, &c.bin, pos));
                if let Some(Cie { personalidad: Some(d), .. }) = cie {
                    pers.push(*d);
                }
                match cie.as_ref().and_then(|cie| leer_fde(&l, &c.bin, ini + 4, fin, cie)) {
                    Some((r, lsda)) => {
                        if let Some(d) = lsda {
                            lsdas.push((r.dir, d));
                        }
                        if r.dir != 0 && c.bin.es_codigo(r.dir) {
                            rangos.push(r);
                        }
                    }
                    None => malas += 1,
                }
            }
            p = fin;
        }
        pers.sort_unstable();
        pers.dedup();
        for d in pers {
            if c.bin.es_codigo(d) {
                c.semilla(d, None, Origen::Excepciones);
            }
        }
        c.rangos.extend(rangos);
        if malas > 0 {
            c.nota(format!("{malas} entradas de .eh_frame ilegibles"));
        }
    }
    aterrizajes(c, lsdas);
}

fn leer_cie(l: &Lector, bin: &Binario, pos: usize) -> Option<Cie> {
    let o = bin.orden();
    let largo = o.u32(l.b, pos)?;
    let mut p = if largo == 0xffff_ffff { pos + 12 } else { pos + 4 };
    if o.u32(l.b, p)? != 0 {
        return None;
    }
    p += 4;
    let version = *l.b.get(p)?;
    p += 1;
    let n = l.b.get(p..)?.iter().take(16).position(|c| *c == 0)?;
    let aum = &l.b[p..p + n];
    p += n + 1;
    if version == 4 {
        p += 2;
    }
    uleb(l.b, &mut p)?;
    sleb(l.b, &mut p)?;
    if version == 1 {
        p += 1;
    } else {
        uleb(l.b, &mut p)?;
    }
    let mut c = Cie { cod_lsda: 0xff, ..Default::default() };
    if aum.first() != Some(&b'z') {
        return Some(c);
    }
    c.con_datos = true;
    uleb(l.b, &mut p)?;
    for a in &aum[1..] {
        match a {
            b'R' => {
                c.cod_dir = *l.b.get(p)?;
                p += 1;
            }
            b'L' => {
                c.cod_lsda = *l.b.get(p)?;
                p += 1;
            }
            b'P' => {
                let cod = *l.b.get(p)?;
                p += 1;
                c.personalidad = l.puntero(bin, &mut p, cod, 0)?;
            }
            b'S' => c.senal = true,
            b'B' | b'G' => {}
            _ => break,
        }
    }
    Some(c)
}

fn leer_fde(l: &Lector, bin: &Binario, mut p: usize, fin: usize, cie: &Cie) -> Option<(Rango, Option<u64>)> {
    let ini = l.puntero(bin, &mut p, cie.cod_dir, 0)?.unwrap_or(0);
    let tam = l.puntero(bin, &mut p, cie.cod_dir & 0x0f, 0)?.unwrap_or(0);
    let mut lsda = None;
    if cie.con_datos {
        let n = uleb(l.b, &mut p)? as usize;
        let sig = p.checked_add(n).filter(|s| *s <= fin)?;
        if n > 0 {
            lsda = l.puntero(bin, &mut p, cie.cod_lsda, ini)?;
        }
        p = sig;
    }
    let sospechoso = marco_alterado(l.b.get(p..fin)?);
    let dir = if cie.senal { ini.wrapping_add(1) } else { ini };
    let fin = ini.checked_add(tam)?;
    Some((Rango { dir, fin, origen: Origen::EhFrame, sospechoso, padre: None }, lsda.filter(|_| ini != 0)))
}

/// Verdadero si las instrucciones CFI cambian la regla del CFA antes de avanzar: la «función» ya tiene marco al empezar.
fn marco_alterado(b: &[u8]) -> bool {
    let mut p = 0;
    while let Some(&o) = b.get(p) {
        p += 1;
        match (o >> 6, o) {
            (1, _) | (_, 1..=4) => return false,
            (2, _) => _ = uleb(b, &mut p),
            (3, _) | (_, 0 | 0x0a | 0x0b | 0x2d) => {}
            (_, 0x0c..=0x0f | 0x12 | 0x13) => return true,
            (_, 5 | 9 | 0x11 | 0x14 | 0x15) => _ = (uleb(b, &mut p), uleb(b, &mut p)),
            (_, 6..=8 | 0x2e) => _ = uleb(b, &mut p),
            _ => return false,
        }
    }
    false
}

/// Puntos de aterrizaje de las LSDA: código al que se entra a mitad de función.
fn aterrizajes(c: &mut Carga, mut lsdas: Vec<(u64, u64)>) {
    lsdas.sort_unstable_by_key(|x| (x.1, x.0));
    lsdas.dedup_by_key(|x| x.1);
    let mut v: Vec<u64> = lsdas
        .par_iter()
        .enumerate()
        .flat_map_iter(|(i, &(func, dir))| {
            // Cada tabla acaba donde empieza la siguiente; así el trabajo total es lineal.
            let tope = lsdas.get(i + 1).map_or(u64::MAX, |s| s.1);
            lsda(&c.bin, func, dir, tope).unwrap_or_default()
        })
        .filter(|d| c.bin.es_codigo(*d))
        .collect();
    c.bin.aterrizajes.append(&mut v);
}

fn lsda(bin: &Binario, func: u64, dir: u64, tope: u64) -> Option<Vec<u64>> {
    let b = bin.desde(dir)?;
    let b = &b[..b.len().min(usize::try_from(tope - dir).unwrap_or(usize::MAX))];
    let l = Lector { b, base: dir, ancho: bin.arquitectura.bytes_puntero() };
    let mut p = 0;
    let cod = *b.first()?;
    p += 1;
    let inicio = l.puntero(bin, &mut p, cod, func)?.unwrap_or(func);
    let cod_tipos = *b.get(p)?;
    p += 1;
    if cod_tipos != 0xff {
        uleb(b, &mut p)?;
    }
    let cod = *b.get(p)?;
    p += 1;
    let fin = usize::try_from(uleb(b, &mut p)?).ok()?.checked_add(p)?.min(b.len());
    let mut v = vec![];
    while p < fin {
        l.puntero(bin, &mut p, cod & 15, 0)?;
        l.puntero(bin, &mut p, cod & 15, 0)?;
        let lp = l.puntero(bin, &mut p, cod & 15, 0)?;
        uleb(b, &mut p)?;
        if let Some(d) = lp {
            v.push(inicio.wrapping_add(d));
        }
    }
    Some(v)
}

/// `.pdata` de x64 y ARM64.
pub fn pdata(c: &mut Carga, dir: u64, tam: u64) {
    let base = c.bin.base;
    let arm = c.bin.arquitectura == Arquitectura::Arm64;
    if c.bin.arquitectura == Arquitectura::X86 {
        return;
    }
    let n = (tam / if arm { 8 } else { 12 }).min(1 << 24);
    let (mut lsdas, mut manejadores) = (vec![], vec![]);
    for i in 0..n {
        let r = if arm { entrada_arm(&c.bin, base, dir + i * 8) } else { entrada_x64(&c.bin, base, dir + i * 12) };
        let Some((r, manejador)) = r else { continue };
        if !c.bin.es_codigo(r.dir) || r.fin <= r.dir {
            continue;
        }
        if let Some((m, datos)) = manejador {
            manejadores.push(m);
            // GCC y Rust para MinGW guardan ahí una LSDA; las de Microsoft tienen otra cabecera.
            if c.bin.leer::<1>(datos) == Some([0xff]) {
                lsdas.push((r.dir, datos));
            }
        }
        c.rangos.push(r);
    }
    manejadores.sort_unstable();
    manejadores.dedup();
    for m in manejadores {
        if c.bin.es_codigo(m) {
            c.semilla(m, None, Origen::Excepciones);
        }
    }
    aterrizajes(c, lsdas);
}

type Entrada = Option<(Rango, Option<(u64, u64)>)>;

fn entrada_x64(bin: &Binario, base: u64, p: u64) -> Entrada {
    let (ini, fin, info) = (bin.u32(p)?, bin.u32(p + 4)?, bin.u32(p + 8)?);
    if ini == 0 {
        return None;
    }
    let va = |r: u32| base.wrapping_add(r.into());
    let mut r = Rango { dir: va(ini), fin: va(fin), origen: Origen::Pdata, sospechoso: false, padre: None };
    if info & 1 != 0 {
        r.padre = bin.u32(va(info & !3)).map(va);
        return Some((r, None));
    }
    let u = va(info);
    let [cab, prologo, codigos, _] = bin.leer::<4>(u)?;
    if !matches!(cab & 7, 1 | 2) {
        return Some((r, None));
    }
    r.sospechoso = prologo == 0 && codigos > 0;
    let tras = u + 4 + u64::from(codigos.div_ceil(2)) * 4;
    let mut manejador = None;
    if cab >> 3 & 4 != 0 {
        // Encadenada: se sigue hasta la primera, con un tope por si forman un ciclo.
        let mut q = tras;
        for _ in 0..32 {
            r.padre = bin.u32(q).map(va);
            let v = bin.u32(q + 8).map(va)?;
            let [cab, _, n, _] = bin.leer::<4>(v)?;
            if cab >> 3 & 4 == 0 {
                break;
            }
            q = v + 4 + u64::from(n.div_ceil(2)) * 4;
        }
        r.padre = r.padre.filter(|p| *p != r.dir);
    } else if cab >> 3 & 3 != 0 {
        manejador = bin.u32(tras).map(|m| (va(m), tras + 4));
    }
    Some((r, manejador))
}

fn entrada_arm(bin: &Binario, base: u64, p: u64) -> Entrada {
    let (ini, d) = (bin.u32(p)?, bin.u32(p + 4)?);
    if ini == 0 {
        return None;
    }
    let dir = base.wrapping_add(ini.into());
    let nuevo = |tam: u32, sospechoso| Rango { dir, fin: dir.saturating_add(u64::from(tam) * 4), origen: Origen::Pdata, sospechoso, padre: None };
    if d & 3 != 0 {
        return Some((nuevo(d >> 2 & 0x7ff, d & 3 == 2), None));
    }
    let x = base.wrapping_add(d.into());
    let cab = bin.u32(x)?;
    let (mut epilogos, mut palabras, mut q) = (cab >> 22 & 31, cab >> 27, x + 4);
    if epilogos == 0 && palabras == 0 {
        let e = bin.u32(q)?;
        (epilogos, palabras) = (e & 0xffff, e >> 16 & 0xff);
        q += 4;
    }
    if cab >> 21 & 1 == 0 {
        q += u64::from(epilogos) * 4;
    }
    let sospechoso = bin.leer::<1>(q) == Some([0xe5]);
    let q = q + u64::from(palabras) * 4;
    let manejador = (cab >> 20 & 1 != 0).then(|| bin.u32(q)).flatten().map(|m| (base.wrapping_add(m.into()), q + 4));
    Some((nuevo(cab & 0x3_ffff, sospechoso), manejador))
}
