//! MPQ, versiones 0 a 3: los archivos de Warcraft III, StarCraft, Diablo II y World of Warcraft, y los mapas de los primeros.
//! Las tablas pueden venir estropeadas a propósito: se lee lo legible y se dice lo demás. La clave de cada archivo cifrado
//! es la que el formato calcula con su nombre; si el nombre no se conoce, no se abre.
use crate::util::*;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;
mod codecs;

const FIRMA: &[u8] = b"MPQ\x1a";
/// Bloque previo que dice dónde está la cabecera.
const PREVIA: &[u8] = b"MPQ\x1b";
const MAPA: &[u8] = b"HM3W";
/// Registros cifrados por un cargador ajeno al formato, que algunos archivos llevan sin nombrarlos.
const AJENO: &[u8] = b"W3XG\r\n\x1a\n";

const PKWARE: u32 = 0x100;
const COMPRIMIDO: u32 = 0x200;
const CIFRADO: u32 = 0x1_0000;
const CLAVE_MOVIDA: u32 = 0x2_0000;
const PARCHE: u32 = 0x10_0000;
const DE_UNA_PIEZA: u32 = 0x100_0000;
const BORRADO: u32 = 0x200_0000;
const CON_SUMAS: u32 = 0x400_0000;
const EXISTE: u32 = 0x8000_0000;

/// Nombres que el propio formato y los mapas de Warcraft III y StarCraft usan siempre.
const FIJOS: &[&str] = &[
    "(listfile)", "(attributes)", "(signature)", "(user data)", "war3map.j", "scripts\\war3map.j", "war3map.lua", "scripts\\war3map.lua", "war3map.w3e", "war3map.w3i", "war3map.wtg", "war3map.wct",
    "war3map.wts", "war3map.w3r", "war3map.w3c", "war3map.w3s", "war3map.w3u", "war3map.w3t", "war3map.w3a", "war3map.w3b", "war3map.w3d", "war3map.w3q", "war3map.w3h", "war3map.mmp",
    "war3map.shd", "war3map.wpm", "war3map.doo", "war3mapUnits.doo", "war3map.imp", "war3mapMap.blp", "war3mapMap.tga", "war3mapMap.b00", "war3mapPreview.tga", "war3mapPreview.blp", "war3mapPath.tga",
    "war3mapMisc.txt", "war3mapSkin.txt", "war3mapExtra.txt", "war3campaign.w3f", "war3campaign.imp", "war3campaign.w3u", "war3campaign.w3t", "war3campaign.w3a", "war3campaign.w3b",
    "war3campaign.w3d", "war3campaign.w3q", "war3campaign.w3h", "war3campaign.wts", "staredit\\scenario.chk", "conversationtest.txt",
    "scripts\\common.j", "scripts\\blizzard.j", "ui\\war3skins.txt", "ui\\worldeditstrings.txt", "ui\\triggerdata.txt", "ui\\miscdata.txt", "ui\\framedef\\framedef.toc", "doodads\\doodads.slk",
    "terrainart\\terrain.slk", "terrainart\\clifftypes.slk", "terrainart\\weather.slk", "terrainart\\water.slk",
];
/// Tablas de datos que un mapa de Warcraft III puede cambiar: dentro citan los nombres de casi todo lo demás.
fn de_datos() -> impl Iterator<Item = String> {
    let casas = ["human", "orc", "undead", "nightelf", "neutral", "campaign", "common", "item", "command", ""];
    let partes = ["unitfunc", "unitstrings", "abilityfunc", "abilitystrings", "upgradefunc", "upgradestrings", "func", "strings"];
    let slk = ["unitdata", "unitbalance", "unitui", "unitweapons", "unitabilities", "unitmetadata", "abilitydata", "abilitybuffdata", "abilitymetadata", "abilitybuffmetadata", "itemdata", "upgradedata", "upgrademetadata", "upgradeeffectmetadata", "destructabledata", "destructablemetadata", "miscmetadata", "uniteditordata"];
    let sonidos = ["abilitysounds", "ambiencesounds", "animlookups", "animsounds", "dialogsounds", "environmentsounds", "midisounds", "portraitanims", "uisounds", "unitacksounds", "unitcombatsounds"];
    casas.into_iter().flat_map(move |c| partes.map(|p| format!("units\\{c}{p}.txt")))
        .chain(["miscdata", "miscgame", "uniteditordata"].map(|n| format!("units\\{n}.txt")))
        .chain(slk.map(|n| format!("units\\{n}.slk")))
        .chain(["lightningdata", "splatdata", "spawndata", "t_spawndata", "ubersplatdata"].map(|n| format!("splats\\{n}.slk")))
        .chain(sonidos.map(|n| format!("ui\\soundinfo\\{n}.slk")))
}

// ------------------------------------------------------------------ cifrado y nombres

static TABLA: LazyLock<[u32; 0x500]> = LazyLock::new(|| {
    let mut t = [0; 0x500];
    let mut s = 0x10_0001u32;
    let mut medio = || {
        s = (s * 125 + 3) % 0x2A_AAAB;
        s & 0xffff
    };
    for i in 0..256 {
        for k in 0..5 {
            t[i + k * 256] = medio() << 16 | medio();
        }
    }
    t
});
/// Suma de un nombre: 0 da su sitio en la tabla, 1 y 2 lo comprueban y 3 es la clave.
fn suma_de(n: &[u8], tipo: usize) -> u32 {
    let (mut a, mut b) = (0x7FED_7FEDu32, 0xEEEE_EEEEu32);
    for c in n {
        let c = if *c == b'/' { b'\\' } else { c.to_ascii_uppercase() };
        a = TABLA[tipo * 256 + c as usize] ^ a.wrapping_add(b);
        b = (c as u32).wrapping_add(a).wrapping_add(b).wrapping_add(b << 5).wrapping_add(3);
    }
    a
}
fn descifra(d: &mut [u8], mut k: u32) {
    let mut s = 0xEEEE_EEEEu32;
    for p in d.as_chunks_mut::<4>().0 {
        s = s.wrapping_add(TABLA[0x400 + (k & 255) as usize]);
        let v = u32::from_le_bytes(*p) ^ k.wrapping_add(s);
        k = (!k << 21).wrapping_add(0x1111_1111) | k >> 11;
        s = v.wrapping_add(s).wrapping_add(s << 5).wrapping_add(3);
        *p = v.to_le_bytes();
    }
}
/// Suma de las tablas nuevas: `lookup3`, de Bob Jenkins, de dominio público.
fn suma_nueva(n: &[u8]) -> u64 {
    let n: Vec<u8> = n.iter().map(|c| if *c == b'/' { b'\\' } else { c.to_ascii_lowercase() }).collect();
    let x = 0xdead_beefu32.wrapping_add(n.len() as u32).wrapping_add(2);
    let (mut a, mut b, mut c) = (x, x, x.wrapping_add(1));
    let mut r = &n[..];
    while !r.is_empty() {
        let mut t = [0u8; 12];
        let k = r.len().min(12);
        t[..k].copy_from_slice(&r[..k]);
        let p = |i: usize| u32::from_le_bytes([t[i], t[i + 1], t[i + 2], t[i + 3]]);
        (a, b, c) = (a.wrapping_add(p(0)), b.wrapping_add(p(4)), c.wrapping_add(p(8)));
        let ultimo = r.len() <= 12;
        r = &r[k..];
        if ultimo {
            for (x, y, z, g) in [(2, 1, 1, 14), (0, 2, 2, 11), (1, 0, 0, 25), (2, 1, 1, 16), (0, 2, 2, 4), (1, 0, 0, 14), (2, 1, 1, 24)] {
                let mut v = [a, b, c];
                v[x] = (v[x] ^ v[y]).wrapping_sub(v[z].rotate_left(g));
                [a, b, c] = v;
            }
        } else {
            for (x, y, z, g) in [(0, 2, 1, 4), (1, 0, 2, 6), (2, 1, 0, 8), (0, 2, 1, 16), (1, 0, 2, 19), (2, 1, 0, 4)] {
                let mut v = [a, b, c];
                v[x] = v[x].wrapping_sub(v[y]) ^ v[y].rotate_left(g);
                v[y] = v[y].wrapping_add(v[z]);
                [a, b, c] = v;
            }
        }
    }
    (b as u64) << 32 | c as u64
}

// ------------------------------------------------------------------ cabecera y tablas

/// Sitios donde puede haber una cabecera: siempre a un múltiplo de 512.
fn cabeceras(b: &[u8]) -> impl Iterator<Item = usize> + '_ {
    memchr::memmem::find_iter(b, b"MPQ").filter(|i| i % 512 == 0).filter_map(|i| match b.get(i..i + 4)? {
        FIRMA => Some(i),
        PREVIA => le32(b, i + 8).ok().and_then(|d| i.checked_add(d as usize)).filter(|j| b.get(*j..).is_some_and(|r| r.starts_with(FIRMA))),
        _ => None,
    })
}
pub fn es_mapa(b: &[u8]) -> bool {
    b.starts_with(MAPA) && cabeceras(b).next().is_some()
}
pub fn es(b: &[u8]) -> bool {
    (b.starts_with(FIRMA) || b.starts_with(PREVIA)) && cabeceras(b).next().is_some()
}

#[derive(Clone, Copy, PartialEq)]
struct Bloque {
    pos: u64,
    comp: u32,
    largo: u32,
    marcas: u32,
}
enum Nombres {
    /// Las dos sumas de cada nombre y su bloque.
    Clasica(HashMap<(u32, u32), Vec<usize>>),
    /// Bits de la suma, y cada una con su bloque.
    Nueva(u32, HashMap<u64, Vec<usize>>),
}
impl Nombres {
    fn bloques(&self, n: &[u8]) -> &[usize] {
        match self {
            Nombres::Clasica(t) => t.get(&(suma_de(n, 1), suma_de(n, 2))),
            Nombres::Nueva(k, t) => t.get(&((suma_nueva(n) | 1 << (k - 1)) & (u64::MAX >> (64 - k)))),
        }.map_or(&[], |v| v)
    }
    fn citados(&self) -> HashSet<usize> {
        match self {
            Nombres::Clasica(t) => t.values().flatten().copied().collect(),
            Nombres::Nueva(_, t) => t.values().flatten().copied().collect(),
        }
    }
}
struct Mpq<'a> {
    b: &'a [u8],
    base: usize,
    sector: usize,
    bloques: Vec<Bloque>,
    nombres: Nombres,
    /// Tramos del archivo con sitio conocido.
    ocupa: Vec<(usize, usize)>,
    notas: Vec<String>,
}
/// Campo de bits de una tabla empaquetada.
fn campo(b: &[u8], i: u64, n: u32) -> Res<u64> {
    if n > 64 {
        return Err("campo de tabla imposible".into());
    }
    let mut t = [0u8; 16];
    let r = b.get(us(i / 8)?..).unwrap_or_default();
    let k = r.len().min(9);
    t[..k].copy_from_slice(&r[..k]);
    if i + n as u64 > b.len() as u64 * 8 {
        return Err("tabla truncada".into());
    }
    Ok((u128::from_le_bytes(t) >> (i % 8)) as u64 & if n == 0 { 0 } else { u64::MAX >> (64 - n) })
}
impl<'a> Mpq<'a> {
    fn abre(b: &'a [u8], base: usize, mapa: bool) -> Res<Self> {
        let tam = lu(b, base + 4)?;
        // Los mapas son siempre de la versión 0, y a menudo mienten en la cabecera para estorbar.
        let version = if mapa { 0 } else { le16(b, base + 12)? };
        if version > 3 {
            return Err(format!("versión {version} de MPQ desconocida"));
        }
        let sector = 512usize << le16(b, base + 14)?.min(15);
        let largo = b.len() - base;
        let (mut hp, mut bp) = (le32(b, base + 16)? as u64, le32(b, base + 20)? as u64);
        let (nh, nb) = (lu(b, base + 24)? & 0xfff_ffff, lu(b, base + 28)? & 0xfff_ffff);
        let mut m = Mpq { b, base, sector, bloques: vec![], nombres: Nombres::Clasica(HashMap::new()), ocupa: vec![(0, base + if version == 0 { 32 } else { tam.clamp(32, 208) })], notas: vec![] };
        let mut altos = None;
        if version >= 1 && tam >= 44 {
            altos = Some(le64(b, base + 32)?).filter(|p| *p != 0);
            hp |= (le16(b, base + 40)? as u64) << 32;
            bp |= (le16(b, base + 42)? as u64) << 32;
        }
        let (mut th, mut tb) = (nh as u64 * 16, nb as u64 * 16);
        if version >= 2 && tam >= 68 {
            let (bet, het) = (le64(b, base + 52)?, le64(b, base + 60)?);
            let (mut lh, mut lb) = (bet.saturating_sub(het), if hp > bet { hp } else { largo as u64 }.saturating_sub(bet));
            if version >= 3 && tam >= 208 {
                (th, tb, lh, lb) = (le64(b, base + 68)?, le64(b, base + 76)?, le64(b, base + 92)?, le64(b, base + 100)?);
            }
            if het != 0 && bet != 0 {
                match m.nuevas((het, lh), (bet, lb)) {
                    Ok(()) => return Ok(m),
                    Err(e) => m.notas.push(format!("tablas nuevas ilegibles, se usan las clásicas: {e}")),
                }
            }
        }
        let hash = m.tabla(hp, th, nh, "(hash table)", "nombres")?;
        let blo = m.tabla(bp, tb, nb, "(block table)", "archivos")?;
        // La parte alta de cada posición, sin cifrar.
        let altos = altos.and_then(|p| tramo(b, base.checked_add(us(p).ok()?)?, nb * 2).ok());
        m.bloques = blo.as_chunks::<16>().0.iter().enumerate().map(|(i, x)| {
            let n = |i: usize| u32::from_le_bytes([x[i], x[i + 1], x[i + 2], x[i + 3]]);
            Bloque { pos: n(0) as u64 | altos.and_then(|a| le16(a, i * 2).ok()).map_or(0, |a| (a as u64) << 32), comp: n(4), largo: n(8), marcas: n(12) }
        }).collect();
        let mut t: HashMap<(u32, u32), Vec<usize>> = HashMap::new();
        for x in hash.as_chunks::<16>().0 {
            let n = |i: usize| u32::from_le_bytes([x[i], x[i + 1], x[i + 2], x[i + 3]]);
            let v = t.entry((n(0), n(4)));
            let k = n(12) as usize;
            if m.bloques.get(k).is_some_and(|b| b.marcas & EXISTE != 0) {
                let v = v.or_default();
                if !v.contains(&k) { v.push(k) }
            }
        }
        if t.is_empty() && !m.bloques.iter().any(|x| m.cabe(x)) {
            return Err("ninguna de sus tablas nombra un archivo".into());
        }
        m.nombres = Nombres::Clasica(t);
        Ok(m)
    }
    /// Tabla clásica, descifrada. Si el archivo se corta antes, lo que haya.
    fn tabla(&mut self, pos: u64, comp: u64, n: usize, clave: &str, que: &str) -> Res<Vec<u8>> {
        let entera = n * 16;
        let ini = self.sitio(pos).ok_or_else(|| format!("la tabla de {que} está fuera del archivo"))?;
        let r = &self.b[ini..];
        let comp = us(comp)?.min(entera);
        let largo = comp.min(r.len()) & !15;
        let k = suma_de(clave.as_bytes(), 3);
        if comp < entera {
            let mut d = tramo(r, 0, comp)?.to_vec();
            descifra(&mut d, k);
            self.ocupa.push((ini, ini + comp));
            return exacto(codecs::sector(&d, entera)?, entera);
        }
        if largo < entera {
            self.notas.push(format!("la tabla de {que} dice tener {n} entradas y el archivo se acaba en la {}", largo / 16));
        }
        let mut d = r[..largo].to_vec();
        descifra(&mut d, k);
        self.ocupa.push((ini, ini + largo));
        Ok(d)
    }
    /// Posición en el archivo. Hay mapas que dan la vuelta a los 32 bits.
    fn sitio(&self, p: u64) -> Option<usize> {
        let x = (self.base as u64).checked_add(p)?;
        [x, x & 0xffff_ffff].into_iter().filter_map(|x| usize::try_from(x).ok()).find(|x| *x < self.b.len())
    }
    fn cabe(&self, x: &Bloque) -> bool {
        x.marcas & EXISTE != 0 && self.sitio(x.pos).is_some_and(|i| i + x.comp as usize <= self.b.len())
    }
    fn nueva(&mut self, (pos, largo): (u64, u64), firma: &[u8], clave: &str) -> Res<Vec<u8>> {
        let ini = self.sitio(pos).ok_or("fuera del archivo")?;
        let d = tramo(self.b, ini, us(largo)?.min(self.b.len() - ini))?;
        if !d.starts_with(firma) || d.len() < 12 {
            return Err("sin su firma".into());
        }
        let n = lu(d, 8)?;
        let mut v = d[12..].to_vec();
        descifra(&mut v, suma_de(clave.as_bytes(), 3));
        self.ocupa.push((ini, ini + d.len()));
        if n > v.len() { exacto(codecs::sector(&v, n.min(256 << 20))?, n) } else { v.truncate(n); Ok(v) }
    }
    /// Tablas de la versión 2 en adelante, con los campos empaquetados en bits.
    fn nuevas(&mut self, het: (u64, u64), bet: (u64, u64)) -> Res<()> {
        let h = self.nueva(het, b"HET\x1a", "(hash table)")?;
        let t = self.nueva(bet, b"BET\x1a", "(block table)")?;
        let n = |i: usize| le32(&t, i * 4);
        let (cuantos, por) = (n(1)? as usize, n(3)? as u64);
        let banderas = n(18)? as usize;
        let marcas = tramo(&t, 76, banderas.checked_mul(4).ok_or("tabla imposible")?)?;
        let cuerpo = &t[76 + marcas.len()..];
        if cuantos as u64 * por > cuerpo.len() as u64 * 8 {
            return Err("tabla de archivos truncada".into());
        }
        let bloques = (0..cuantos as u64).map(|i| {
            let c = |a: usize| campo(cuerpo, i * por + n(a)? as u64, n(a + 5)?);
            let k = if banderas == 0 { EXISTE } else { le32(marcas, us(c(7)?)?.saturating_mul(4))? };
            Ok(Bloque { pos: c(4)?, largo: c(5)? as u32, comp: c(6)? as u32, marcas: k })
        }).collect::<Res<Vec<_>>>()?;
        let sumas = &cuerpo[(cuantos as u64 * por).div_ceil(8) as usize..];
        let (paso, util) = (n(14)? as u64, n(16)?);
        let (total, bits, salto, indice) = (lu(&h, 8)?, le32(&h, 12)?, le32(&h, 16)? as u64, le32(&h, 24)?);
        if !(9..=64).contains(&bits) || util != bits - 8 {
            return Err("sumas de nombres imposibles".into());
        }
        let primeros = tramo(&h, 32, total)?;
        let mut v: HashMap<u64, Vec<usize>> = HashMap::new();
        for (i, a) in primeros.iter().enumerate().filter(|x| *x.1 != 0) {
            let k = campo(&h[32 + total..], i as u64 * salto, indice)?;
            if k < cuantos as u64 && bloques[k as usize].marcas & EXISTE != 0 {
                v.entry((*a as u64) << util | campo(sumas, k * paso, util)?).or_default().push(k as usize);
            }
        }
        self.bloques = bloques;
        self.nombres = Nombres::Nueva(bits, v);
        Ok(())
    }
    /// Contenido de un bloque. Sin nombre no hay clave.
    fn lee(&self, x: &Bloque, nombre: Option<&[u8]>, max: usize) -> Res<Vec<u8>> {
        let largo = x.largo as usize;
        if largo == 0 {
            return Ok(vec![]);
        }
        if largo > max {
            return Err(TOPE.into());
        }
        let d = self.sitio(x.pos).and_then(|i| self.b.get(i..i + x.comp as usize)).ok_or("su sitio está fuera del archivo")?;
        let clave = if x.marcas & CIFRADO != 0 {
            let n = nombre.ok_or(SIN_NOMBRE)?;
            let n = n.rsplit(|c| matches!(c, b'\\' | b'/')).next().unwrap_or(n);
            let k = suma_de(n, 3);
            Some(if x.marcas & CLAVE_MOVIDA != 0 { k.wrapping_add(x.pos as u32) ^ x.largo } else { k })
        } else {
            None
        };
        let trozo = |d: &[u8], i: usize, n: usize| -> Res<Vec<u8>> {
            let mut d = d.to_vec();
            if let Some(k) = clave { descifra(&mut d, k.wrapping_add(i as u32)) }
            if d.len() >= n {
                d.truncate(n);
                return Ok(d);
            }
            let v = if x.marcas & COMPRIMIDO != 0 { codecs::sector(&d, n) } else if x.marcas & PKWARE != 0 { codecs::pkware(&d, n) } else { return Err("datos truncados".into()) };
            exacto(v?, n)
        };
        if x.marcas & DE_UNA_PIEZA != 0 {
            return trozo(d, 0, largo);
        }
        let n = largo.div_ceil(self.sector);
        let hasta = |i: usize| self.sector.min(largo - i * self.sector);
        if x.marcas & (COMPRIMIDO | PKWARE) == 0 {
            return (0..n).try_fold(Vec::with_capacity(largo), |mut v, i| {
                v.extend(trozo(tramo(d, i * self.sector, hasta(i))?, i, hasta(i))?);
                Ok(v)
            });
        }
        let mut t = tramo(d, 0, (n + 1) * 4).map_err(|_| "su tabla de sectores no cabe")?.to_vec();
        if let Some(k) = clave { descifra(&mut t, k.wrapping_sub(1)) }
        // La tabla empieza por su propio tamaño: si no, la clave o el archivo están mal.
        let previsto = (n + 1 + (x.marcas & CON_SUMAS != 0) as usize) * 4;
        if ![previsto, (n + 1) * 4].contains(&lu(&t, 0)?) {
            return Err("tabla de sectores inválida".into());
        }
        (0..n).try_fold(vec![], |mut v, i| {
            let (a, z) = (lu(&t, i * 4)?, lu(&t, i * 4 + 4)?);
            v.extend(trozo(d.get(a..z).ok_or("sector fuera de sitio")?, i, hasta(i))?);
            Ok(v)
        })
    }
}
/// Lista de nombres que da la persona, uno por línea: muchos MPQ no llevan la suya.
pub static NOMBRES: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
const SIN_NOMBRE: &str = "cifrado y sin nombre conocido";

// ------------------------------------------------------------------ nombres

/// Posibles nombres de archivo dentro de un contenido: rutas entre comillas, separadas por comas o acabadas en cero.
fn citas(b: &[u8], pasa: impl FnMut(&[u8])) {
    let pasa = std::cell::RefCell::new(pasa);
    let pasa = |t: &[u8]| (pasa.borrow_mut())(t);
    for t in b.split(|c| *c < 32 || matches!(c, b'"' | b'=' | b',' | b';' | b'|' | b'<' | b'>')) {
        let t = t.trim_ascii();
        // Con una extensión de una a cuatro letras.
        let punto = t.iter().rposition(|c| *c == b'.');
        if t.len() > 200 || !punto.is_some_and(|p| p > 0 && (2..=5).contains(&(t.len() - p)) && t[p + 1..].iter().all(u8::is_ascii_alphanumeric)) {
            continue;
        }
        let p = punto.unwrap_or(0);
        let mut limpio = Vec::with_capacity(t.len());
        t.iter().for_each(|c| if *c != b'\\' || limpio.last() != Some(&b'\\') { limpio.push(*c) });
        pasa(&limpio);
        let p = p - (t.len() - limpio.len());
        let (tronco, ext) = (&limpio[..p.min(limpio.len())], limpio[p.min(limpio.len())..].to_ascii_lowercase());
        // El juego pide un modelo o una imagen por una extensión y admite la otra.
        let otras: &[&str] = match &ext[..] {
            b".mdl" | b".mdx" => &[".mdx", ".mdl", "_portrait.mdx", "_portrait.mdl"],
            b".blp" | b".tga" | b".dds" => &[".blp", ".tga", ".dds"],
            _ => &[],
        };
        let con = |t: &[u8]| {
            pasa(t);
            otras.iter().for_each(|e| pasa(&[t, e.as_bytes()].concat()));
        };
        con(tronco);
        con(&[b"war3mapImported\\", tronco].concat());
        pasa(&[b"war3mapImported\\", &limpio[..]].concat());
        // Cada botón tiene su versión apagada.
        let hoja = tronco.iter().rposition(|c| *c == b'\\').map_or(0, |i| i + 1);
        con(&[b"ReplaceableTextures\\CommandButtonsDisabled\\DIS", &tronco[hoja..]].concat());
        // Las importaciones llevan un octeto de clase delante, que puede parecer una letra.
        if limpio.len() > 1 { pasa(&limpio[1..]) }
    }
}
/// Extensión para lo que no tiene nombre, por su contenido.
fn extension(b: &[u8]) -> &'static str {
    let e = |m: &[u8]| b.starts_with(m);
    match b {
        _ if e(b"BLP0") || e(b"BLP1") || e(b"BLP2") => "blp",
        _ if e(b"MDLX") => "mdx",
        _ if e(b"RIFF") && b.get(8..12) == Some(b"WAVE") => "wav",
        _ if e(b"RIFF") && b.get(8..12) == Some(b"AVI ") => "avi",
        _ if e(b"ID3") || b.len() > 4 && b[0] == 0xff && b[1] & 0xe6 == 0xe2 && b[2] >> 4 != 15 => "mp3",
        _ if e(b"OggS") => "ogg",
        _ if e(b"fLaC") => "flac",
        _ if e(b"\x89PNG") => "png",
        _ if e(b"\xff\xd8\xff") => "jpg",
        _ if e(b"DDS ") => "dds",
        _ if e(b"GIF8") => "gif",
        _ if e(b"W3E!") => "w3e",
        _ if e(b"MP3W") => "wpm",
        _ if e(b"W3do") => "doo",
        _ if e(b"ID;") => "slk",
        _ if e(b"\0\x01\0\0\0") || e(b"OTTO") => "ttf",
        _ if e(b"MPQ\x1a") => "mpq",
        _ if e(b"PK\x03\x04") => "zip",
        _ if b.len() > 18 && b[1] <= 1 && matches!(b[2], 1 | 2 | 3 | 9 | 10 | 11) && matches!(b[16], 8 | 15 | 16 | 24 | 32) && b[17] & 0xc0 == 0 && (b[12] | b[13]) != 0 && (b[14] | b[15]) != 0 => "tga",
        _ if !b.is_empty() && b.iter().take(4096).all(|c| *c >= 32 || matches!(c, b'\t' | b'\r' | b'\n')) => "txt",
        _ => "bin",
    }
}
/// Los nombres antiguos no dicen su codificación: UTF-8 si lo es y, si no, un carácter por octeto.
fn texto(n: &[u8]) -> String {
    std::str::from_utf8(n).map_or_else(|_| n.iter().map(|c| *c as char).collect(), Into::into)
}

/// Registros cifrados por un cargador ajeno: cuántos y cuánto ocupan. No se abren.
fn ajenos(b: &[u8], ocupa: &mut Vec<(usize, usize)>) -> (usize, usize) {
    let (mut n, mut total, mut hasta) = (0, 0, 0);
    for i in memchr::memmem::find_iter(b, AJENO) {
        if i < hasta { continue }
        // Cabecera y cola suman 230 octetos.
        hasta = lu(b, i + 16).ok().and_then(|l| i.checked_add(l)?.checked_add(230)).filter(|f| *f <= b.len()).unwrap_or(b.len());
        n += 1;
        total += hasta - i;
        ocupa.push((i, hasta));
    }
    (n, total)
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let mapa = b.starts_with(MAPA);
    let mut fallo = "no se encuentra su cabecera".to_string();
    // Puede haber cabeceras falsas delante de la buena.
    let m = cabeceras(b).take(64).find_map(|i| Mpq::abre(b, i, mapa).map_err(|e| fallo = e).ok()).ok_or(fallo)?;
    m.notas.iter().for_each(|n| s.aviso(n));
    contenido(&m, s)
}
fn contenido(m: &Mpq, s: &mut Salida) -> Res<()> {
    let citados = m.nombres.citados();
    let mut nombre: HashMap<usize, Vec<Vec<u8>>> = HashMap::new();
    let mut hechos: HashMap<usize, Res<Vec<u8>>> = HashMap::new();
    let mut probados: HashSet<Vec<u8>> = HashSet::new();
    let mut toca: Vec<usize> = vec![];
    let mut nuevo = |t: &[u8], nombre: &mut HashMap<usize, Vec<Vec<u8>>>, toca: &mut Vec<usize>| {
        if t.is_empty() || probados.contains(t) { return }
        for k in m.nombres.bloques(t) {
            let v = nombre.entry(*k).or_default();
            // La segunda forma de escribir el mismo nombre no es otro archivo.
            if !v.iter().any(|x| x.eq_ignore_ascii_case(t)) { v.push(t.to_vec()) }
            toca.push(*k);
        }
        if probados.len() < 1 << 20 { probados.insert(t.to_vec()); }
    };
    FIJOS.iter().for_each(|n| nuevo(n.as_bytes(), &mut nombre, &mut toca));
    de_datos().for_each(|n| nuevo(n.as_bytes(), &mut nombre, &mut toca));
    // La lista del propio archivo manda en cómo se escribe cada nombre.
    let lista: Vec<Vec<u8>> = m.nombres.bloques(b"(listfile)").iter().filter_map(|k| m.lee(&m.bloques[*k], Some(b"(listfile)"), s.queda().min(64 << 20)).ok()).collect();
    for l in lista.iter().flat_map(|l| l.split(|c| matches!(c, b'\r' | b'\n' | b';'))) {
        nuevo(l.trim_ascii(), &mut nombre, &mut toca);
    }
    for l in NOMBRES.get().into_iter().flat_map(|l| l.split(|c| matches!(c, b'\r' | b'\n'))) {
        nuevo(l.trim_ascii(), &mut nombre, &mut toca);
    }
    // Lo que no va cifrado se lee ya; lo demás, según se conoce su nombre. Cada contenido puede nombrar a otros.
    toca.extend(citados.iter().filter(|k| m.bloques[**k].marcas & CIFRADO == 0));
    let mut previsto = 0u64;
    while !toca.is_empty() {
        toca.sort_unstable();
        toca.dedup();
        toca.retain(|k| !hechos.contains_key(k));
        let mut sigue = vec![];
        for t in toca.chunks(256) {
            // Quien miente en los tamaños no reserva más de lo permitido.
            previsto += t.iter().map(|k| m.bloques[*k].largo as u64).filter(|n| *n <= s.queda() as u64).sum::<u64>();
            if previsto > s.queda() as u64 {
                return Err(TOPE.into());
            }
            let v: Vec<_> = t.par_iter().map(|k| {
                let x = &m.bloques[*k];
                if x.marcas & (PARCHE | BORRADO) != 0 { return (*k, Err(if x.marcas & BORRADO != 0 { "marcado como borrado" } else { "es un parche de otro archivo" }.to_string()), vec![]) }
                // Con varios nombres solo uno da la clave.
                let con: Vec<Option<&[u8]>> = nombre.get(k).map_or(vec![None], |v| v.iter().map(|n| Some(&n[..])).collect());
                let mut d = Err(String::new());
                for n in con {
                    d = protegido(|| m.lee(x, n, s.queda()));
                    if d.is_ok() { break }
                }
                let mut c = vec![];
                if let Ok(d) = &d && !matches!(extension(d), "mp3" | "wav" | "tga" | "blp" | "jpg" | "png" | "dds" | "ogg") {
                    citas(d, |t| if !m.nombres.bloques(t).is_empty() { c.push(t.to_vec()) });
                }
                (*k, d, c)
            }).collect();
            for (k, d, c) in v {
                hechos.insert(k, d);
                c.iter().for_each(|t| nuevo(t, &mut nombre, &mut sigue));
            }
        }
        toca = sigue;
    }
    // Sumas de comprobación que da el propio archivo.
    let sumas = m.nombres.bloques(b"(attributes)").iter().find_map(|k| hechos.get(k)?.as_ref().ok()).filter(|a| le32(a, 0) == Ok(100) && le32(a, 4).is_ok_and(|f| f & 1 != 0)).cloned();
    let mut orden: Vec<usize> = (0..m.bloques.len()).filter(|k| m.bloques[*k].marcas & EXISTE != 0).collect();
    orden.sort_by_key(|k| !citados.contains(k));
    let ancho = m.bloques.len().to_string().len().max(8);
    let (mut sin_clave, mut sueltos, mut distintos, mut ocupa) = (0, 0, 0, m.ocupa.clone());
    let mut fallos: Vec<(String, String)> = vec![];
    for k in orden {
        let x = &m.bloques[k];
        if let Some(i) = m.sitio(x.pos).filter(|_| m.cabe(x)) { ocupa.push((i, i + x.comp as usize)) }
        let propio = nombre.get(&k).and_then(|v| v.first());
        let d = match hechos.remove(&k) {
            Some(d) => d,
            None if citados.contains(&k) => Err(SIN_NOMBRE.into()),
            // Ningún nombre lleva a él: solo si se lee bien.
            None => match protegido(|| m.lee(x, None, s.queda())) {
                Ok(d) if !d.is_empty() => Ok(d),
                _ => { sueltos += 1; continue }
            },
        };
        match d {
            Ok(d) => {
                if let Some(c) = sumas.as_ref().and_then(|a| le32(a, 8 + 4 * k).ok()).filter(|c| *c != 0) {
                    let mut r = flate2::Crc::new();
                    r.update(&d);
                    distintos += (r.sum() != c && propio.is_none_or(|n| !n.starts_with(b"("))) as usize;
                }
                let n = propio.map_or_else(|| format!("file{k:0ancho$}.{}", extension(&d)), |n| texto(n));
                s.poner(&n, d)?;
            }
            Err(e) if e == TOPE => return Err(e),
            Err(e) if e == SIN_NOMBRE => sin_clave += 1,
            Err(e) => fallos.push((propio.map_or_else(|| format!("file{k:0ancho$}"), |n| texto(n)), e)),
        }
    }
    if sin_clave > 0 {
        s.aviso(format!("{sin_clave} archivos cifrados sin abrir: su clave sale de su nombre, que no consta aquí; LEVIATHAN_NOMBRES puede dar un archivo con la lista de nombres, uno por línea"));
    }
    fallos.into_iter().for_each(|(n, e)| s.aviso(format!("{}: {e}", sanear(&n))));
    if sueltos > 0 {
        s.aviso(format!("{sueltos} entradas de la tabla de archivos sin nombre que lleve a ellas y sin contenido legible"));
    }
    if distintos > 0 {
        s.aviso(format!("{distintos} archivos no coinciden con su suma de comprobación"));
    }
    let (n, total) = ajenos(m.b, &mut ocupa);
    if n > 0 {
        s.aviso(format!("{n} registros W3XG, {total} bytes: contenido cifrado por un cargador ajeno al formato MPQ, que ninguna tabla nombra; no se abre"));
    }
    ocupa.sort_unstable();
    let (mut fin, mut libres) = (0, 0);
    for (a, z) in ocupa.into_iter().chain([(m.b.len(), m.b.len())]) {
        if a > fin { libres += m.b[fin..a].iter().filter(|c| **c != 0).count() }
        fin = fin.max(z);
    }
    if libres > 4096 {
        s.aviso(format!("{libres} bytes que ninguna tabla nombra: no se sabe qué son"));
    }
    Ok(())
}
