//! Datos de GameMaker (data.win, game.unx, game.droid…): textos, imágenes, sonidos y lista de código.
use crate::util::*;
use crate::{Arbol, Extraido, Informe};
use std::collections::HashMap;
use std::ops::Range;

pub fn es(c: &[u8]) -> bool {
    c.starts_with(b"FORM") && c.get(8..12) == Some(b"GEN8")
}
pub struct General {
    pub codigo: u8,
    pub version: String,
    pub nombre: String,
    pub nativo: bool,
}
struct Datos<'a> {
    b: &'a [u8],
    partes: HashMap<[u8; 4], Range<usize>>,
}
impl<'a> Datos<'a> {
    fn abrir(b: &'a [u8]) -> Res<Self> {
        let mut l = Lector::nuevo(b, false);
        l.i = 8;
        let mut partes = HashMap::new();
        while l.queda() >= 8 {
            let mut n = [0; 4];
            n.copy_from_slice(l.bytes(4)?);
            let k = l.u32()? as usize;
            let i = l.i;
            if l.bytes(k).is_err() {
                return Err(format!("sección {} incompleta", String::from_utf8_lossy(&n)));
            }
            partes.insert(n, i..i + k);
        }
        Ok(Datos { b, partes })
    }
    /// Las posiciones de texto apuntan a sus letras; el largo va justo delante.
    fn texto(&self, p: u32) -> Option<String> {
        let p = p as usize;
        let n = le32(self.b, p.checked_sub(4)?).ok()? as usize;
        tramo(self.b, p, n).ok().filter(|_| n < 1 << 24).map(|t| String::from_utf8_lossy(t).into_owned())
    }
    /// Lista de posiciones con que empiezan casi todas las secciones.
    fn lista(&self, n: &[u8; 4]) -> Vec<usize> {
        let Some(r) = self.partes.get(n) else { return vec![] };
        let mut l = Lector::nuevo(&self.b[..r.end], false);
        l.i = r.start;
        let Ok(k) = l.cuenta(4) else { return vec![] };
        (0..k).map_while(|_| l.u32().ok()).map(|x| x as usize).collect()
    }
    fn general(&self) -> Res<General> {
        let r = self.partes.get(b"GEN8").ok_or("sin sección GEN8")?;
        let mut l = Lector::nuevo(&self.b[r.clone()], false);
        l.u8()?;
        let codigo = l.u8()?;
        l.bytes(2 + 4 * 5 + 16)?;
        let nombre = self.texto(l.u32()?).unwrap_or_default();
        let v: Vec<String> = (0..4).map(|_| l.u32().map(|x| x.to_string())).collect::<Res<_>>()?;
        Ok(General { codigo, version: v.join("."), nombre, nativo: self.partes.get(b"CODE").is_none_or(|r| r.len() < 8) })
    }
}
pub fn general(a: &dyn Arbol, r: &str) -> Res<General> {
    let b = a.leer(r).ok_or("no se pudo leer")?;
    Datos::abrir(&b)?.general()
}
fn largo_png(b: &[u8]) -> Option<usize> {
    let mut i = 8usize;
    loop {
        let n = u32::from_be_bytes(b.get(i..i + 4)?.try_into().ok()?) as usize;
        let t = b.get(i + 4..i + 8)?;
        i = i.checked_add(n)?.checked_add(12).filter(|i| *i <= b.len())?;
        if t == b"IEND" {
            return Some(i);
        }
    }
}
pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    for r in a.rutas() {
        if es(&a.trozo(r, 0, 12)) && let Some(b) = a.leer(r) && let Err(e) = uno(r, &b, inf, salida) {
            inf.nota(format!("{r}: {e}"));
        }
    }
}
fn uno(r: &str, b: &[u8], inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) -> Res<()> {
    let d = Datos::abrir(b)?;
    let g = d.general()?;
    let base = format!("{}/", ruta_segura(r));
    let mut pon = |n: String, datos: Vec<u8>| salida(Extraido { ruta: format!("{base}{n}"), datos });
    // Textos, en el orden del archivo.
    let mut t = String::from("indice,texto\n");
    for (k, p) in d.lista(b"STRG").iter().enumerate() {
        if let Some(x) = u32::try_from(p + 4).ok().and_then(|p| d.texto(p)) {
            t += &format!("{k},{}\n", csv(&x));
        }
    }
    pon("textos.csv".into(), t.into_bytes());
    // Nombre de los elementos de cada clase: siempre es su primer campo.
    let mut t = String::from("clase,indice,nombre\n");
    for (n, c) in [(b"SOND", "sonido"), (b"SPRT", "sprite"), (b"BGND", "fondo"), (b"PATH", "ruta"), (b"SCPT", "guion"), (b"FONT", "fuente"), (b"OBJT", "objeto"), (b"ROOM", "sala"), (b"SHDR", "sombreador"), (b"CODE", "codigo")] {
        for (k, p) in d.lista(n).iter().enumerate() {
            let x = le32(b, *p).ok().and_then(|x| d.texto(x)).unwrap_or_default();
            t += &format!("{c},{k},{}\n", csv(&x));
        }
    }
    pon("elementos.csv".into(), t.into_bytes());
    // Imágenes: hojas de sprites completas.
    if let Some(r) = d.partes.get(b"TXTR") {
        let s = &b[r.clone()];
        let (mut i, mut k, mut raras) = (0, 0, 0);
        while let Some(p) = memchr::memchr2_iter(0x89, b'2', &s[i..]).map(|p| p + i).find(|p| s[*p..].starts_with(b"\x89PNG\r\n\x1a\n") || s[*p..].starts_with(b"2zoq")) {
            i = p + 4;
            if s[p] == b'2' {
                raras += 1;
                continue;
            }
            if let Some(n) = largo_png(&s[p..]) {
                pon(format!("texturas/{k}.png"), s[p..p + n].to_vec());
                i = p + n;
            }
            k += 1;
        }
        if raras > 0 {
            inf.nota(format!("{base}: {raras} texturas en formato QOI comprimido, sin conversión"));
        }
    }
    // Sonidos: la sección AUDO los guarda; SOND da sus nombres.
    let mut nombres: HashMap<i32, String> = HashMap::new();
    for p in d.lista(b"SOND") {
        let c = |k: usize| le32(b, p.saturating_add(4 * k)).ok();
        if let (Some(f), Some(id)) = (c(3).and_then(|x| d.texto(x)), c(8)) {
            nombres.entry(id as i32).or_insert(f);
        }
    }
    let mut usados = std::collections::HashSet::new();
    for (k, p) in d.lista(b"AUDO").iter().enumerate() {
        let Ok(x) = le32(b, *p).and_then(|n| tramo(b, p + 4, n as usize)) else {
            inf.nota(format!("{base}: sonido {k} fuera del archivo"));
            continue;
        };
        let ext = if x.starts_with(b"RIFF") { ".wav" } else if x.starts_with(b"OggS") { ".ogg" } else { ".bin" };
        let n = nombres.get(&(k as i32)).map(|n| nombre_seguro(n.rsplit_once('.').map_or(n, |x| x.0))).unwrap_or_else(|| k.to_string());
        let n = if usados.insert(n.to_lowercase()) { n } else { format!("{n}_{k}") };
        pon(format!("sonidos/{n}{ext}"), x.to_vec());
    }
    inf.nota(if g.nativo { format!("{base}: el código está compilado a nativo (YYC): se analiza en el ejecutable") } else { format!("{base}: el código intermedio de GameMaker solo se lista, no se decompila") });
    Ok(())
}
