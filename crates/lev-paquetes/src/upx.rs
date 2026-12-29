//! Retira UPX de ejecutables ELF x86-64 y PE de Windows (x86 y x86-64), sin ejecutarlos.
//! Implementación propia a partir del formato: NRV2B/2D/2E, LZMA y el filtro de llamadas.
use crate::util::*;

const MARCA: &[u8] = b"UPX!";

pub fn es(b: &[u8]) -> bool {
    if b.starts_with(b"\x7fELF") {
        return l_info(b).is_ok();
    }
    Pe::leer(b).is_ok_and(|p| p.secciones.len() >= 2 && (p.secciones[0].nombre.starts_with(b"UPX") || cabecera(b, &p).is_ok()))
}
pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let queda = s.queda();
    let v = if b.starts_with(b"\x7fELF") { elf(b, queda, s)? } else { pe(b, queda)? };
    s.poner("original", v)
}

// ------------------------------------------------------------------ códecs

/// Lector de bits de NRV: palabras de 1, 2 o 4 bytes, intercaladas con los datos.
struct Bits<'a> {
    d: &'a [u8],
    i: usize,
    acu: u32,
    quedan: u32,
    ancho: u32,
}
impl Bits<'_> {
    fn byte(&mut self) -> Res<u32> {
        let x = *self.d.get(self.i).ok_or("datos NRV truncados")?;
        self.i += 1;
        Ok(x as u32)
    }
    fn bit(&mut self) -> Res<u32> {
        if self.quedan == 0 {
            self.acu = 0;
            for k in 0..self.ancho {
                self.acu |= self.byte()? << (8 * k);
            }
            self.quedan = 8 * self.ancho;
        }
        self.quedan -= 1;
        Ok(self.acu >> self.quedan & 1)
    }
}
#[derive(PartialEq, Clone, Copy)]
enum Nrv {
    B,
    D,
    E,
}

fn nrv(d: &[u8], largo: usize, v: Nrv, ancho: u32) -> Res<Vec<u8>> {
    let mal = "datos NRV dañados";
    let mut b = Bits { d, i: 0, acu: 0, quedan: 0, ancho };
    let mut sal: Vec<u8> = vec![];
    let mut ultimo = 1u32;
    loop {
        while b.bit()? == 1 {
            if sal.len() == largo {
                return Err(mal.into());
            }
            let x = b.byte()? as u8;
            sal.push(x);
        }
        // Distancia: número de Elias con un bit de parada entre cifras.
        let mut dist = 1u32;
        loop {
            dist = dist * 2 + b.bit()?;
            if dist > 0x100_0002 {
                return Err(mal.into());
            }
            if b.bit()? == 1 {
                break;
            }
            if v != Nrv::B {
                dist = (dist - 1) * 2 + b.bit()?;
            }
        }
        // En 2D y 2E, el primer bit de la longitud viaja en la distancia.
        let mut n;
        if dist == 2 {
            dist = ultimo;
            n = if v == Nrv::B { 0 } else { b.bit()? };
        } else {
            dist = (dist.wrapping_sub(3) << 8) | b.byte()?;
            if dist == u32::MAX {
                break;
            }
            n = 0;
            if v != Nrv::B {
                n = !dist & 1;
                dist >>= 1;
            }
            dist += 1;
            ultimo = dist;
        }
        let elias = |b: &mut Bits| -> Res<u32> {
            let mut n = 1u32;
            loop {
                n = n * 2 + b.bit()?;
                if n as usize >= largo.max(4) {
                    return Err(mal.into());
                }
                if b.bit()? == 1 {
                    return Ok(n);
                }
            }
        };
        n = match v {
            Nrv::E if n == 1 => 1 + b.bit()?,
            Nrv::E if b.bit()? == 1 => 3 + b.bit()?,
            Nrv::E => elias(&mut b)? + 3,
            _ => {
                if v == Nrv::B {
                    n = b.bit()?;
                }
                match n * 2 + b.bit()? {
                    0 => elias(&mut b)? + 2,
                    n => n,
                }
            }
        };
        n += (dist > if v == Nrv::B { 0xd00 } else { 0x500 }) as u32;
        let ini = sal.len().checked_sub(dist as usize).ok_or(mal)?;
        let n = n as usize + 1;
        if n > largo - sal.len() {
            return Err(mal.into());
        }
        for k in 0..n {
            sal.push(sal[ini + k]);
        }
    }
    exacto(sal, largo)
}

fn descomprimir(metodo: u8, d: &[u8], largo: usize) -> Res<Vec<u8>> {
    let v = match metodo {
        2..=4 => Nrv::B,
        5..=7 => Nrv::D,
        8..=10 => Nrv::E,
        14 => {
            // Dos bytes propios de UPX: pb en el primero, y lp y lc en el segundo.
            let c = tramo(d, 0, 2)?;
            return lzma_crudo(&d[2..], largo, ((c[1] & 15) as u32, (c[1] >> 4) as u32, (c[0] & 7) as u32));
        }
        m => return Err(format!("método de UPX {m} no admitido")),
    };
    nrv(d, largo, v, [4, 1, 2][(metodo as usize - 2) % 3])
}

fn poner32(b: &mut [u8], i: usize, x: u32) -> Res<()> {
    poner(b, i, &x.to_le_bytes())
}
fn poner(b: &mut [u8], i: usize, d: &[u8]) -> Res<()> {
    i.checked_add(d.len()).and_then(|f| b.get_mut(i..f)).ok_or("escritura fuera de la imagen")?.copy_from_slice(d);
    Ok(())
}

/// Deshace el filtro: los destinos de CALL, JMP y saltos condicionales se guardaron absolutos,
/// en orden inverso y con `cto` en el primer byte.
fn desfiltrar(b: &mut [u8], id: u8, cto: u8, base: u32) -> Res<()> {
    let es_salto = |b: &[u8], i: usize, fin: usize| match id {
        0x24 => b[i] == 0xe8,
        0x25 => b[i] == 0xe9,
        0x49 if i > 0 && i != fin && b[i - 1] == 0x0f && b[i] & 0xf0 == 0x80 => true,
        _ => b[i] & 0xfe == 0xe8,
    };
    match id {
        0 => return Ok(()),
        0x24 | 0x25 | 0x26 | 0x36 | 0x46 | 0x49 => {}
        0x80..=0x8f => return mru(b, id, cto),
        _ => return Err(format!("filtro de UPX 0x{id:x} no admitido")),
    }
    let (mut i, mut fin) = (0, 0);
    while i + 5 < b.len() {
        if es_salto(b, i, fin) && b[i + 1] == cto {
            let x = be32(b, i + 1)?.wrapping_sub((i as u32 + 1).wrapping_add(base)).wrapping_sub((cto as u32) << 24);
            poner32(b, i + 1, x)?;
            i += 5;
            fin = i;
        } else {
            i += 1;
        }
    }
    Ok(())
}

/// Filtros 0x80 a 0x8f: además recuerdan los últimos 32 destinos.
fn mru(b: &mut [u8], id: u8, cto: u8) -> Res<()> {
    const N: usize = 32;
    let modo_call = (1 + (id & 15)) % 3;
    let modo_jmp = ((1 + (id & 15)) / 3) % 3;
    let (mut v, mut mano, mut cola) = ([0u32; N], 0usize, 0usize);
    let (mut i, mut fin) = (0, 0);
    while i + 5 < b.len() {
        let jcc = i > 0 && i != fin && b[i] == 0x0f && b[i - 1] & 0xf0 == 0x80;
        let modo = match b[i] {
            0xe8 => modo_call,
            0xe9 => modo_jmp,
            _ if jcc => modo_jmp,
            _ => {
                i += 1;
                continue;
            }
        };
        if b[i + 1] != cto || modo == 0 {
            i += 1;
            continue;
        }
        let mut x = be32(b, i + 1)?.wrapping_sub((cto as u32) << 24);
        if modo == 2 {
            let nuevo = x & 1 == 1;
            x >>= 1;
            if nuevo {
                mano = (mano + N - 1) % N;
                v[mano] = x;
            } else {
                if x as usize >= N {
                    return Err("filtro de UPX dañado".into());
                }
                let k = (x as usize + mano) % N;
                x = v[k];
                mano = (mano + N - 1) % N;
                if v[mano] != 0 {
                    v[k] = v[mano];
                } else {
                    cola = (cola + N - 1) % N;
                    let t = std::mem::take(&mut v[cola]);
                    v[k] = t;
                }
                v[mano] = x;
            }
        }
        poner32(b, i + 1, x.wrapping_sub(i as u32 + 1))?;
        if jcc {
            b.swap(i - 1, i);
        }
        i += 5;
        fin = i;
    }
    Ok(())
}

fn adler(d: &[u8], ini: u32) -> u32 {
    let (mut a, mut b) = (ini & 0xffff, ini >> 16);
    for t in d.chunks(5552) {
        for x in t {
            a += *x as u32;
            b += a;
        }
        a %= 65521;
        b %= 65521;
    }
    b << 16 | a
}

/// Cabecera de 32 bytes que UPX deja junto a los datos.
struct Cabecera {
    version: u8,
    metodo: u8,
    adler: u32,
    largo: usize,
    comp: usize,
    filtro: u8,
    cto: u8,
}
fn leer_cabecera(b: &[u8], i: usize) -> Res<Cabecera> {
    let p = tramo(b, i, 32)?;
    let suma = p[4..31].iter().map(|x| *x as u32).sum::<u32>() % 251;
    if !p.starts_with(MARCA) || p[4] < 10 || p[31] as u32 != suma {
        return Err("cabecera de UPX dañada".into());
    }
    Ok(Cabecera { version: p[4], metodo: p[6], adler: le32(p, 8)?, largo: lu(p, 16)?, comp: lu(p, 20)?, filtro: p[28], cto: p[29] })
}

// ------------------------------------------------------------------ ELF

/// Posición de `l_info`: tras las cabeceras de programa o, en una biblioteca, tras lo que quedó sin
/// comprimir. Un programa que solo menciona UPX no tiene detrás tamaños y un bloque coherentes.
fn l_info(b: &[u8]) -> Res<usize> {
    let vale = |i: usize| -> Res<bool> {
        let (version, formato) = (tramo(b, i + 10, 1)?[0], tramo(b, i + 11, 1)?[0]);
        let (total, bloque) = (lu(b, i + 16)?, lu(b, i + 20)?);
        let (n, c) = (lu(b, i + 24)?, lu(b, i + 28)?);
        Ok((10..=20).contains(&version) && (1..64).contains(&formato) && total >= bloque && bloque >= n && n >= 52 && c <= n && c > 0)
    };
    memchr::memmem::find_iter(b, MARCA)
        .filter_map(|k| k.checked_sub(4))
        .find(|i| vale(*i) == Ok(true))
        .ok_or_else(|| "no está comprimido con UPX".into())
}

struct Seg {
    marcas: u32,
    pos: usize,
    largo: usize,
}
/// Segmentos que se cargan en memoria.
fn segmentos(cab: &[u8]) -> Res<Vec<Option<Seg>>> {
    if le64(cab, 32)? != 64 {
        return Err("cabecera ELF dañada".into());
    }
    (0..le16(cab, 56)? as usize)
        .map(|k| {
            let i = 64 + k * 56;
            Ok((le32(cab, i)? == 1).then_some(Seg { marcas: le32(cab, i + 4)?, pos: us(le64(cab, i + 8)?)?, largo: us(le64(cab, i + 32)?)? }))
        })
        .collect()
}

/// Lee la cadena de bloques: cada uno con tamaños, método y filtro.
struct Bloques<'a> {
    b: &'a [u8],
    i: usize,
    max: usize,
    adler: u32,
}
impl Bloques<'_> {
    fn siguiente(&mut self) -> Res<Vec<u8>> {
        let (n, c) = (lu(self.b, self.i)?, lu(self.b, self.i + 4)?);
        let x = tramo(self.b, self.i + 8, 4)?;
        if n == 0 || c == 0 || c > n || n > self.max {
            return Err("bloque de UPX dañado".into());
        }
        let d = tramo(self.b, self.i + 12, c)?;
        self.i += 12 + c;
        let v = if c == n {
            d.to_vec()
        } else {
            let mut v = descomprimir(x[0], d, n)?;
            desfiltrar(&mut v, x[1], x[2], 0)?;
            v
        };
        self.adler = adler(&v, self.adler);
        Ok(v)
    }
    fn tramo(&mut self, sal: &mut [u8], mut pos: usize, mut largo: usize) -> Res<()> {
        while largo > 0 {
            let v = self.siguiente()?;
            largo = largo.checked_sub(v.len()).ok_or("bloque de UPX dañado")?;
            poner(sal, pos, &v)?;
            pos += v.len();
        }
        Ok(())
    }
}

fn elf(b: &[u8], queda: usize, s: &mut Salida) -> Res<Vec<u8>> {
    if b.get(4..6) != Some(&[2, 1]) || le16(b, 18)? != 62 {
        return Err("de los ELF solo se admiten los de x86-64".into());
    }
    let inf = l_info(b)?;
    let (total, max) = (lu(b, inf + 16)?, lu(b, inf + 20)?);
    if total > queda || max > queda {
        return Err(TOPE.into());
    }
    // Ningún método comprime más de unas mil veces.
    if total / 2048 > b.len() {
        return Err("tamaño original imposible".into());
    }
    let mut sal = vec![0; total];
    let mut q = Bloques { b, i: inf + 24, max, adler: 1 };
    let ini = q.i;
    let cab = q.siguiente()?;
    if !cab.starts_with(b"\x7fELF") {
        return Err("la cabecera original no se recuperó".into());
    }
    let segs = segmentos(&cab)?;
    let dinamico = biblioteca(b)?;
    if let Some(dir) = dinamico {
        // Biblioteca: lo que usa el enlazador antes de arrancar se dejó sin comprimir.
        let propios = segmentos(b)?;
        let n_cab = 64 + segs.len() * 56;
        if cab.len() != n_cab {
            return Err("biblioteca comprimida con una versión antigua de UPX, no admitida".into());
        }
        poner(&mut sal, 0, &cab)?;
        poner(&mut sal, n_cab, b.get(n_cab..inf).ok_or("cabecera dañada")?)?;
        let mut primero = true;
        for g in segs.iter().flatten().filter(|g| g.marcas & 2 == 0) {
            let hecho = if std::mem::take(&mut primero) { inf } else { 0 };
            q.tramo(&mut sal, suma(g.pos, hecho)?, g.largo.saturating_sub(hecho))?;
        }
        for (g, p) in segs.iter().zip(&propios) {
            if let (Some(g), Some(p)) = (g, p) && g.marcas & 2 != 0 {
                poner(&mut sal, g.pos, tramo(b, p.pos, g.largo)?)?;
            }
        }
        let cargador = q.i.next_multiple_of(4);
        huecos(&mut q, &segs, total, &mut sal)?;
        restaurar_inicio(b, cargador, dir, &segs, &propios, &mut sal, s)?;
    } else {
        q = Bloques { b, i: ini, max, adler: 1 };
        for g in segs.iter().flatten() {
            q.tramo(&mut sal, g.pos, g.largo)?;
        }
        huecos(&mut q, &segs, total, &mut sal)?;
    }
    // El final puede faltar si alguien borró las marcas; los datos ya están completos.
    match memchr::memmem::rfind_iter(b, MARCA).take(8).find_map(|i| leer_cabecera(b, i).ok()) {
        Some(c) if c.adler != q.adler => s.aviso("la suma de comprobación de UPX no coincide"),
        Some(_) => {}
        None => s.aviso("falta la cabecera final de UPX: no se pudo comprobar la suma"),
    }
    Ok(sal)
}

/// Lo que hay entre segmentos y tras el último (secciones, símbolos) va en bloques aparte,
/// detrás del cargador de UPX.
fn huecos(q: &mut Bloques, segs: &[Option<Seg>], total: usize, sal: &mut [u8]) -> Res<()> {
    let v: Vec<&Seg> = segs.iter().flatten().filter(|g| g.largo > 0).collect();
    let mut h = vec![];
    for g in &v {
        let fin = suma(g.pos, g.largo)?;
        let sig = v.iter().map(|x| x.pos).filter(|p| *p >= fin).min().unwrap_or(total);
        if sig > fin {
            h.push((fin, sig - fin));
        }
    }
    let Some(primero) = h.first() else { return Ok(()) };
    // La posición depende de la versión de UPX: se busca la única cadena que cuadra hasta su final.
    let cuadra = |mut i: usize| -> bool {
        for (_, n) in &h {
            let mut n = *n;
            while n > 0 {
                let (Ok(u), Ok(c)) = (lu(q.b, i), lu(q.b, i + 4)) else { return false };
                if u == 0 || c == 0 || c > u || u > n {
                    return false;
                }
                n -= u;
                i = i.saturating_add(12 + c);
            }
        }
        lu(q.b, i) == Ok(0) && tramo(q.b, i + 4, 4).is_ok_and(|m| m == MARCA)
    };
    let tam = u32::try_from(primero.1.min(q.max)).unwrap_or(0).to_le_bytes();
    let resto = q.b.get(q.i..).unwrap_or_default();
    q.i += memchr::memmem::find_iter(resto, &tam).find(|k| cuadra(q.i + k)).ok_or("no se encontraron los datos posteriores a los segmentos")?;
    for (pos, n) in h {
        q.tramo(sal, pos, n)?;
    }
    Ok(())
}

/// Tabla dinámica (posición, tamaño) si es una biblioteca y no un ejecutable PIE.
fn biblioteca(b: &[u8]) -> Res<Option<(usize, usize)>> {
    for k in 0..le16(b, 56)? as usize {
        let i = 64 + k * 56;
        if le32(b, i)? == 2 {
            let (p, n) = (us(le64(b, i + 8)?)?, us(le64(b, i + 32)?)?);
            let d = tramo(b, p, n)?;
            // DT_FLAGS_1 con DF_1_PIE.
            let pie = d.chunks_exact(16).any(|e| le64(e, 0) == Ok(0x6fff_fffb) && le64(e, 8).is_ok_and(|v| v & 0x0800_0000 != 0));
            return Ok((!pie).then_some((p, n)));
        }
    }
    Ok(None)
}

/// UPX se engancha en DT_INIT o en la primera función de DT_INIT_ARRAY: se devuelve el valor original.
fn restaurar_inicio(b: &[u8], cargador: usize, (dp, dn): (usize, usize), segs: &[Option<Seg>], propios: &[Option<Seg>], sal: &mut [u8], s: &mut Salida) -> Res<()> {
    let dir = |v: u64| -> Res<usize> {
        for k in 0..le16(b, 56)? as usize {
            let i = 64 + k * 56;
            let (va, n) = (le64(b, i + 16)?, le64(b, i + 32)?);
            if le32(b, i)? == 1 && v >= va && v - va < n {
                return us(v - va + le64(b, i + 8)?);
            }
        }
        Err("dirección fuera de los segmentos".into())
    };
    // De posición en el archivo comprimido a posición en el original.
    let fuera = |p: usize| -> usize {
        segs.iter().zip(propios).find_map(|(g, q)| {
            let (g, q) = (g.as_ref()?, q.as_ref()?);
            (p >= q.pos && p - q.pos < g.largo).then(|| p - q.pos + g.pos)
        }).unwrap_or(p)
    };
    let d = tramo(b, dp, dn)?;
    let campo = |t: u64| (0..dn / 16).find(|k| le64(d, k * 16) == Ok(t));
    if let Some(k) = campo(12) {
        // El valor original está en los datos con que empieza el cargador, a veces tras un hueco.
        let viejo = le32(b, cargador + if le32(b, cargador)? == 0 { 12 } else { 8 })? as u64;
        let p = fuera(dp + k * 16);
        if viejo == 0 {
            return poner(sal, p, &[0; 16]);
        }
        return poner(sal, p + 8, &viejo.to_le_bytes());
    }
    // Sin DT_INIT: la reubicación original se guardó en el primer símbolo, que siempre está vacío.
    let nulo = campo(0).ok_or("tabla dinámica dañada")?;
    let va = le64(d, nulo * 16 + 8)?;
    if va == 0 {
        return Ok(());
    }
    let (rela, sim) = (dir(va)?, dir(le64(d, campo(6).ok_or("falta la tabla de símbolos")? * 16 + 8)?)?);
    let guardada = tramo(b, sim, 24)?;
    poner(sal, fuera(dp + nulo * 16) + 8, &[0; 8])?;
    poner(sal, fuera(rela) + 8, &guardada[8..])?;
    poner(sal, fuera(sim), &[0; 24])?;
    // UPX no guarda el puntero que pisó: se repone el que pondrá la reubicación al cargar.
    s.aviso("el primer puntero de DT_INIT_ARRAY se dedujo de su reubicación");
    poner(sal, fuera(dir(le64(guardada, 0)?)?), &guardada[16..])
}

// ------------------------------------------------------------------ PE

struct Seccion {
    nombre: [u8; 8],
    va: usize,
    tam: usize,
    pos: usize,
}
struct Pe {
    /// Posición de la firma «PE».
    pe: usize,
    ancho: bool,
    secciones: Vec<Seccion>,
    marcas: u16,
    directorios: Vec<(usize, usize)>,
}
fn secciones(b: &[u8], i: usize, n: usize) -> Res<Vec<Seccion>> {
    (0..n)
        .map(|k| {
            let s = tramo(b, i + k * 40, 40)?;
            let mut nombre = [0; 8];
            nombre.copy_from_slice(&s[..8]);
            Ok(Seccion { nombre, va: lu(s, 12)?, tam: lu(s, 16)?, pos: lu(s, 20)? })
        })
        .collect()
}
/// Tamaño de la cabecera NT completa y posición de los directorios de datos.
fn medidas(ancho: bool) -> (usize, usize) {
    if ancho { (264, 136) } else { (248, 120) }
}
impl Pe {
    fn leer(b: &[u8]) -> Res<Self> {
        if !b.starts_with(b"MZ") {
            return Err("no es un PE".into());
        }
        let pe = lu(b, 60)?;
        if tramo(b, pe, 4)? != b"PE\0\0" {
            return Err("no es un PE".into());
        }
        let ancho = le16(b, suma(pe, 24)?)? == 0x20b;
        let (_, dd) = medidas(ancho);
        let directorios = (0..16).map(|k| Ok((lu(b, pe + dd + k * 8)?, lu(b, pe + dd + k * 8 + 4)?))).collect::<Res<_>>()?;
        let n = le16(b, pe + 6)? as usize;
        Ok(Pe { pe, ancho, marcas: le16(b, pe + 22)?, secciones: secciones(b, pe + 24 + le16(b, pe + 20)? as usize, n)?, directorios })
    }
}
/// La cabecera de UPX está justo delante, o al principio, de los datos de la segunda sección.
fn cabecera(b: &[u8], p: &Pe) -> Res<(Cabecera, usize)> {
    let ini = p.secciones.get(1).ok_or("faltan secciones")?.pos;
    let z = ini.saturating_sub(64);
    let t = b.get(z..b.len().min(ini.saturating_add(1024))).ok_or("sección fuera del archivo")?;
    memchr::memmem::find_iter(t, MARCA).find_map(|k| Some((leer_cabecera(b, z + k).ok()?, z + k + 32))).ok_or_else(|| "falta la cabecera de UPX: dañada o borrada a propósito".into())
}

const EXPORT: usize = 0;
const IMPORT: usize = 1;
const RECURSOS: usize = 2;
const RELOC: usize = 5;

/// Imagen original en memoria, desde la dirección de su primera sección.
struct Imagen {
    v: Vec<u8>,
    base: usize,
}
impl Imagen {
    fn en(&self, rva: usize) -> Res<usize> {
        rva.checked_sub(self.base).ok_or_else(|| "dirección fuera de la imagen".into())
    }
    fn poner(&mut self, rva: usize, d: &[u8]) -> Res<()> {
        let i = self.en(rva)?;
        poner(&mut self.v, i, d)
    }
}
/// Texto acabado en cero, con el cero.
fn asciiz(b: &[u8], i: usize) -> Res<&[u8]> {
    let t = b.get(i..).ok_or("texto fuera del archivo")?;
    Ok(&t[..=t.iter().position(|c| *c == 0).ok_or("texto sin final")?])
}

fn pe(b: &[u8], queda: usize) -> Res<Vec<u8>> {
    let p = Pe::leer(b)?;
    let maquina = le16(b, p.pe + 4)?;
    if !matches!(maquina, 0x14c | 0x8664) {
        return Err("de los PE solo se admiten los de x86 y x86-64".into());
    }
    let (c, ini) = cabecera(b, &p)?;
    if !(12..=14).contains(&c.version) {
        return Err(format!("versión de formato {} no admitida", c.version));
    }
    if c.largo > queda / 2 {
        return Err(TOPE.into());
    }
    let v = descomprimir(c.metodo, tramo(b, ini, c.comp)?, c.largo)?;
    if adler(&v, 1) != c.adler {
        return Err("la suma de comprobación no coincide".into());
    }
    // Al final, la posición de la cabecera original y de los datos para reconstruir las tablas.
    let mut x = lu(&v, c.largo.checked_sub(4).ok_or("truncado")?)?;
    let (n_cab, dd) = medidas(p.ancho);
    let mut cab = tramo(&v, x, n_cab)?.to_vec();
    if !cab.starts_with(b"PE\0\0") {
        return Err("la cabecera original no se recuperó".into());
    }
    x += n_cab;
    let n = le16(&cab, 6)? as usize;
    let tabla = tramo(&v, x, n * 40)?.to_vec();
    let sec = secciones(&tabla, 0, n)?;
    x += n * 40;
    let exacta = c.version == 14;
    let (mut marcas_ex, mut huecos) = (0, vec![]);
    if exacta {
        let z = c.largo.checked_sub(12).ok_or("truncado")?;
        marcas_ex = le32(&v, z)?;
        let g = lu(&v, z + 4)?;
        huecos = tramo(&v, z.checked_sub(g).ok_or("truncado")?, g)?.to_vec();
    }
    let base = sec.first().ok_or("sin secciones")?.va;
    let mut im = Imagen { v, base };
    // El código se filtró con su posición dentro de la imagen.
    let mut codigo = lu(&cab, 44)?;
    if exacta && codigo == 0 {
        codigo = base;
    }
    if c.filtro != 0 {
        let (i, n) = (im.en(codigo)?, lu(&cab, 28)?);
        let z = i.checked_add(n).and_then(|f| im.v.get_mut(i..f)).ok_or("código fuera de la imagen")?;
        desfiltrar(z, c.filtro, c.cto, i as u32)?;
    }
    if !exacta && p.marcas & 1 != 0 {
        let m = le16(&cab, 22)? | 1;
        poner(&mut cab, 22, &m.to_le_bytes())?;
        poner(&mut cab, dd + RELOC * 8, &[0; 8])?;
    }
    let od = |cab: &[u8], k: usize| -> Res<(usize, usize)> { Ok((lu(cab, dd + k * 8)?, lu(cab, dd + k * 8 + 4)?)) };
    // Tablas que UPX dejó sin comprimir, en la tercera sección y siguientes.
    let datos = |k: usize| -> Res<(&[u8], usize)> {
        let s = p.secciones.get(k).ok_or("falta una sección")?;
        Ok((tramo(b, s.pos, s.tam)?, s.va))
    };
    if exacta {
        x += if marcas_ex & 2 != 0 { 8 } else { 0 };
    } else if od(&cab, IMPORT)?.0 != 0 && od(&cab, IMPORT)?.1 > 20 {
        let (d, va) = datos(2)?;
        importaciones(&mut im, x, d, p.directorios[IMPORT].0.checked_sub(va).ok_or("importaciones dañadas")?, od(&cab, IMPORT)?.0, p.ancho)?;
        x += 8;
    }
    let (rd, rn) = od(&cab, RELOC)?;
    let con_reloc = rd != 0 && rn != 0 && le16(&cab, 22)? & 1 == 0;
    if con_reloc && (!exacta || marcas_ex & 1 != 0) {
        if rn == 8 {
            im.poner(rd, &[0, 0, 0, 0, 8, 0, 0, 0])?;
        } else {
            let t = reubicaciones(&mut im, x, &cab, p.ancho)?;
            x += 5;
            if !exacta {
                im.poner(rd, &t)?;
                poner32(&mut cab, dd + RELOC * 8 + 4, t.len() as u32)?;
            }
        }
    }
    if !exacta {
        let (e, en) = od(&cab, EXPORT)?;
        if en != 0 && e != p.directorios[EXPORT].0 {
            let (d, va) = datos(2)?;
            let t = exportaciones(d, va, p.directorios[EXPORT], e)?;
            im.poner(e, &t)?;
        }
        if od(&cab, RECURSOS)?.1 != 0 && p.directorios[RECURSOS].1 != 0 {
            let (d, va) = datos(p.secciones.len() - 1)?;
            let iconos = le16(&im.v, x)?;
            recursos(&mut im, d, va, p.directorios[RECURSOS].0, od(&cab, RECURSOS)?.0, iconos)?;
        }
        // La tabla de direcciones y las importaciones enlazadas ya no son válidas, ni la suma.
        poner(&mut cab, dd + 12 * 8, &[0; 8])?;
        poner(&mut cab, dd + 11 * 8, &[0; 8])?;
        poner32(&mut cab, 88, 0)?;
    }
    let alinear = lu(&cab, 60)?;
    if alinear == 0 || alinear > 1 << 20 {
        return Err("cabecera original dañada".into());
    }
    if !exacta {
        // `upx -d` deja aquí un valor recalculado; este coincide con el del original.
        let primera = sec.iter().map(|s| s.pos).find(|p| *p != 0).ok_or("ninguna sección tiene datos")?;
        poner32(&mut cab, 84, primera as u32)?;
    }
    let mut sal = [&b[..p.pe], &cab, &tabla].concat();
    let mut orden: Vec<&Seccion> = sec.iter().filter(|s| s.pos != 0).collect();
    if exacta {
        orden.sort_by_key(|s| s.pos);
    }
    let mut h = &huecos[..];
    for (k, s) in orden.iter().enumerate() {
        let n = if exacta { s.tam } else { s.tam.checked_next_multiple_of(alinear).ok_or("sección dañada")? };
        if exacta {
            let g = s.pos.checked_sub(sal.len()).filter(|g| *g <= h.len()).ok_or("secciones solapadas")?;
            sal.extend(&h[..g]);
            h = &h[g..];
        } else if k == 0 {
            if s.pos < sal.len() || s.pos > queda {
                return Err("cabecera original dañada".into());
            }
            sal.resize(s.pos, 0);
        }
        if sal.len().saturating_add(n) > queda {
            return Err(TOPE.into());
        }
        let i = im.en(s.va)?;
        let d = im.v.get(i..).ok_or("sección fuera de la imagen")?;
        sal.extend(&d[..n.min(d.len())]);
        sal.resize(sal.len() + n.saturating_sub(d.len()), 0);
    }
    // Lo que venía pegado detrás del ejecutable.
    let u = p.secciones.last().ok_or("sin secciones")?;
    let fin = suma(u.pos, u.tam)?.next_multiple_of(lu(b, p.pe + 60)?.clamp(1, 1 << 20));
    sal.extend(b.get(fin..).unwrap_or_default());
    Ok(sal)
}

fn importaciones(im: &mut Imagen, x: usize, d: &[u8], ini: usize, tabla: usize, ancho: bool) -> Res<()> {
    let mal = "importaciones dañadas";
    let lista = lu(&im.v, x)?;
    let nombres = lu(&im.v, x + 4)?;
    let n = if ancho { 8 } else { 4 };
    let mi = d.get(ini..).ok_or(mal)?;
    // La lista se sobrescribe al reconstruir: se trabaja con una copia.
    let l = im.v.get(lista..).ok_or(mal)?.to_vec();
    /// Una importación: por nombre, por ordinal o ya resuelta en la tabla de UPX.
    enum Que<'a> {
        Nombre(&'a [u8]),
        Ordinal(u16),
        En(usize),
    }
    let (mut i, mut dlls) = (0, vec![]);
    while le32(&l, i)? != 0 {
        let (dll, iat) = (asciiz(mi, lu(&l, i)?)?, lu(&l, i + 4)?);
        i += 8;
        let mut v = vec![];
        loop {
            match *l.get(i).ok_or(mal)? {
                0 => break,
                1 => {
                    let t = asciiz(&l, i + 1)?;
                    i += 1 + t.len();
                    v.push(Que::Nombre(t));
                }
                0xff => {
                    v.push(Que::Ordinal(le16(&l, i + 1)?));
                    i += 3;
                }
                _ => {
                    v.push(Que::En(lu(&l, i + 1)?));
                    i += 5;
                }
            }
        }
        i += 1;
        dlls.push((dll, iat, v));
    }
    let largo: usize = dlls.iter().map(|x| x.0.len()).sum();
    let (mut p_dll, mut p_nom) = (nombres, nombres + largo.next_multiple_of(2));
    let ini_nom = p_nom;
    let mut desc = tabla;
    for (dll, iat, v) in dlls {
        if nombres != 0 {
            im.poner(p_dll, dll)?;
            im.poner(desc + 12, &(p_dll as u32).to_le_bytes())?;
            p_dll += dll.len();
        } else {
            let p = lu(&im.v, im.en(desc + 12)?)?;
            im.poner(p, dll)?;
        }
        let mut p = iat + im.base;
        im.poner(desc + 16, &(p as u32).to_le_bytes())?;
        for q in v {
            let valor = match q {
                Que::Nombre(t) if nombres != 0 => {
                    // Cada nombre lleva delante dos bytes y empieza en posición par.
                    p_nom -= (p_nom - ini_nom) & 1;
                    im.poner(p_nom + 2, t)?;
                    let r = p_nom;
                    p_nom += 2 + t.len();
                    r as u64
                }
                Que::Nombre(t) => {
                    let r = lu(&im.v, im.en(p)?)?;
                    im.poner(suma(r, 2)?, t)?;
                    p += n;
                    continue;
                }
                Que::Ordinal(o) => o as u64 | if ancho { 1 << 63 } else { 1 << 31 },
                Que::En(k) if ancho => le64(mi, k)?,
                Que::En(k) => le32(mi, k)? as u64,
            };
            im.poner(p, &valor.to_le_bytes()[..n])?;
            p += n;
        }
        im.poner(p, &[0; 8][..n])?;
        desc += 20;
    }
    Ok(())
}

/// Aplica las reubicaciones comprimidas y devuelve la tabla en el formato de Windows.
fn reubicaciones(im: &mut Imagen, x: usize, cab: &[u8], ancho: bool) -> Res<Vec<u8>> {
    let mut i = lu(&im.v, x)?;
    if tramo(&im.v, x + 4, 1)?[0] & 6 != 0 {
        return Err("reubicaciones de 16 bits no admitidas".into());
    }
    let imagen = if ancho { le64(cab, 48)? } else { le32(cab, 52)? as u64 };
    let mut puntos = vec![];
    let mut pc = 0usize;
    loop {
        let c = tramo(&im.v, i, 1)?[0] as usize;
        i += 1;
        if c == 0 {
            break;
        }
        let mut d = c;
        if c >= 0xf0 {
            d = (c & 15) << 16 | le16(&im.v, i)? as usize;
            i += 2;
            if d == 0 {
                d = lu(&im.v, i)?;
                i += 4;
            }
        }
        // La primera distancia se cuenta desde cuatro bytes antes de la imagen.
        pc = if puntos.is_empty() { d.checked_sub(4) } else { pc.checked_add(d) }.ok_or("reubicaciones dañadas")?;
        if d < 4 {
            return Err("reubicaciones dañadas".into());
        }
        tramo(&im.v, pc, 4)?;
        puntos.push(pc);
    }
    let suma = imagen.wrapping_add(im.base as u64);
    for p in &puntos {
        if ancho {
            let v = be64(&im.v, *p)?.wrapping_add(suma);
            poner(&mut im.v, *p, &v.to_le_bytes())?;
        } else {
            let v = be32(&im.v, *p)?.wrapping_add(suma as u32);
            poner32(&mut im.v, *p, v)?;
        }
    }
    let tipo: u16 = if ancho { 10 } else { 3 } << 12;
    let mut t: Vec<u8> = vec![];
    for g in puntos.chunk_by(|a, b| (a + im.base) >> 12 == (b + im.base) >> 12) {
        let n = (8 + g.len() * 2).next_multiple_of(4);
        t.extend((((g[0] + im.base) & !0xfff) as u32).to_le_bytes());
        t.extend((n as u32).to_le_bytes());
        for p in g {
            t.extend((tipo | ((p + im.base) & 0xfff) as u16).to_le_bytes());
        }
        t.resize(t.len().next_multiple_of(4), 0);
    }
    Ok(t)
}

fn exportaciones(d: &[u8], va: usize, (ini, largo): (usize, usize), nuevo: usize) -> Res<Vec<u8>> {
    let en = |rva: usize| rva.checked_sub(va).ok_or_else(|| "exportaciones dañadas".to_string());
    let e = tramo(d, en(ini)?, 40)?;
    let (nf, nn) = (lu(e, 20)?, lu(e, 24)?);
    let fun = tramo(d, en(lu(e, 28)?)?, nf.saturating_mul(4))?;
    let nom = tramo(d, en(lu(e, 32)?)?, nn.saturating_mul(4))?;
    let ord = tramo(d, en(lu(e, 36)?)?, nn.saturating_mul(2))?;
    // Cabecera, funciones, nombres, ordinales y textos, en ese orden.
    let (p_fun, p_nom) = (40, 40 + nf * 4);
    let p_ord = p_nom + nn * 4;
    let p_dll = p_ord + nn * 2;
    let mut t = e.to_vec();
    t.extend(fun);
    t.extend(nom);
    t.extend(ord);
    t.extend(asciiz(d, en(lu(e, 12)?)?)?);
    for (k, v) in [(12, p_dll), (28, p_fun), (32, p_nom), (36, p_ord)] {
        poner32(&mut t, k, (nuevo + v) as u32)?;
    }
    // Un nombre repetido muchas veces inflaría la tabla: nunca ocupa más que la original.
    let cabe = |t: &Vec<u8>| if t.len() > largo.saturating_add(4096) + p_dll { Err("exportaciones dañadas".to_string()) } else { Ok(()) };
    for k in 0..nn {
        let x = asciiz(d, en(lu(nom, k * 4)?)?)?;
        let p = (nuevo + t.len()) as u32;
        poner32(&mut t, p_nom + k * 4, p)?;
        t.extend(x);
        cabe(&t)?;
    }
    // Las funciones que apuntan dentro de la tabla son reenvíos a otra DLL.
    for k in 0..nf {
        let f = lu(fun, k * 4)?;
        if f >= ini && f - ini < largo {
            let x = asciiz(d, en(f)?)?;
            let p = (nuevo + t.len()) as u32;
            poner32(&mut t, p_fun + k * 4, p)?;
            t.extend(x);
            cabe(&t)?;
        }
    }
    t.resize(t.len().next_multiple_of(4), 0);
    Ok(t)
}

/// Devuelve cada recurso a su sitio y, si el índice original se borró, lo reconstruye.
fn recursos(im: &mut Imagen, d: &[u8], va: usize, raiz: usize, destino: usize, iconos: u16) -> Res<()> {
    let r0 = raiz.checked_sub(va).ok_or("recursos dañados")?;
    /// Recorrido previo: (posición, nivel, tipo de recurso).
    struct Nodo<'a> {
        datos: &'a [u8],
        hoja: bool,
        /// Por cada entrada: identificador, nombre y nodo hijo.
        hijos: Vec<(u32, Option<&'a [u8]>, usize)>,
        nuevo: Option<u32>,
    }
    let mut nodos: Vec<Nodo> = vec![];
    let mut pila = vec![(r0, 0u32, 0u32, None::<(usize, usize)>)];
    let mut sin_icono = iconos;
    while let Some((p, nivel, tipo, padre)) = pila.pop() {
        if nodos.len() > 100_000 {
            return Err("recursos dañados".into());
        }
        let yo = nodos.len();
        if let Some((a, k)) = padre {
            nodos[a].hijos[k].2 = yo;
        }
        if nivel == 3 {
            let h = tramo(d, p, 16)?;
            let (o, n) = (lu(h, 0)?, lu(h, 4)?);
            let mut nuevo = None;
            if o > raiz {
                let i = o - va;
                let orig = le32(d, i.checked_sub(4).ok_or("recursos dañados")?)?;
                im.poner(orig as usize, tramo(d, i, n)?)?;
                if sin_icono != 0 && tipo == 14 {
                    im.poner(orig as usize + 4, &sin_icono.to_le_bytes())?;
                    sin_icono = 0;
                }
                nuevo = Some(orig);
            }
            nodos.push(Nodo { datos: h, hoja: true, hijos: vec![], nuevo });
            continue;
        }
        let h = tramo(d, p, 16)?;
        let n = le16(h, 12)? as usize + le16(h, 14)? as usize;
        let (mut hijos, mut abajo) = (vec![], vec![]);
        for k in 0..n {
            let (id, c) = (le32(d, p + 16 + k * 8)?, lu(d, p + 20 + k * 8)?);
            let nombre = if id >> 31 == 1 {
                let q = r0 + (id & 0x7fff_ffff) as usize;
                Some(tramo(d, q, le16(d, q)? as usize * 2 + 2)?)
            } else {
                None
            };
            if (c >> 31 == 1) != (nivel < 2) {
                return Err("índice de recursos con una forma no admitida".into());
            }
            hijos.push((id, nombre, 0));
            abajo.push((r0 + (c & 0x7fff_ffff), nivel + 1, if nivel == 0 { id } else { tipo }, Some((yo, k))));
        }
        pila.extend(abajo.into_iter().rev());
        nodos.push(Nodo { datos: h, hoja: false, hijos, nuevo: None });
    }
    if lu(&im.v, im.en(destino)? + 12)? != 0 {
        return Ok(());
    }
    // Primero los nodos en el orden del recorrido, y luego los nombres.
    let (mut pos, mut t) = (vec![], 0);
    for n in &nodos {
        pos.push(t);
        t += 16 + n.hijos.len() * 8;
    }
    let mut v = vec![0; t];
    for (n, p) in nodos.iter().zip(&pos) {
        poner(&mut v, *p, n.datos)?;
        if let Some(x) = n.nuevo {
            poner32(&mut v, *p, x)?;
        }
        for (k, (id, nombre, h)) in n.hijos.iter().enumerate() {
            let mut id = *id;
            if let Some(x) = nombre {
                id = v.len() as u32 | 1 << 31;
                v.extend(*x);
            }
            poner32(&mut v, p + 16 + k * 8, id)?;
            poner32(&mut v, p + 20 + k * 8, pos[*h] as u32 | if nodos[*h].hoja { 0 } else { 1 << 31 })?;
        }
    }
    v.resize(v.len().next_multiple_of(4), 0);
    im.poner(destino, &v)
}
