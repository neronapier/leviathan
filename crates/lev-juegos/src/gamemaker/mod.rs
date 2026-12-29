//! Datos de GameMaker (data.win, game.unx, game.droid…): textos, imágenes, sonidos y lista de código.
pub mod bytecode;
mod eleva;
mod escribe;
mod texturas;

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
    /// Las dos primeras cifras tal como están en el archivo.
    pub cifras: [u32; 2],
    pub nombre: String,
    pub nativo: bool,
}
pub struct Datos<'a> {
    pub b: &'a [u8],
    pub partes: HashMap<[u8; 4], Range<usize>>,
}
impl<'a> Datos<'a> {
    pub fn abrir(b: &'a [u8]) -> Res<Self> {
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
    pub fn texto(&self, p: u32) -> Option<String> {
        let p = p as usize;
        let n = le32(self.b, p.checked_sub(4)?).ok()? as usize;
        tramo(self.b, p, n).ok().filter(|_| n < 1 << 24).map(|t| String::from_utf8_lossy(t).into_owned())
    }
    /// Lista de posiciones con que empiezan casi todas las secciones.
    pub fn lista(&self, n: &[u8; 4]) -> Vec<usize> {
        let Some(r) = self.partes.get(n) else { return vec![] };
        let mut l = Lector::nuevo(&self.b[..r.end], false);
        l.i = r.start;
        let Ok(k) = l.cuenta(4) else { return vec![] };
        // Un elemento repetido solo aparece en archivos dañados y multiplicaría el trabajo.
        let mut vistos = std::collections::HashSet::new();
        (0..k).map_while(|_| l.u32().ok()).map(|x| if x == 0 || vistos.insert(x) { x as usize } else { 0 }).collect()
    }
    pub fn general(&self) -> Res<General> {
        let r = self.partes.get(b"GEN8").ok_or("sin sección GEN8")?;
        let mut l = Lector::nuevo(&self.b[r.clone()], false);
        l.u8()?;
        let codigo = l.u8()?;
        l.bytes(2 + 4 * 5 + 16)?;
        let nombre = self.texto(l.u32()?).unwrap_or_default();
        let v = [l.u32()?, l.u32()?, l.u32()?, l.u32()?];
        let mut version = v.map(|x| x.to_string()).join(".");
        // Desde 2.3 el número ya no cambia: las secciones dicen, al menos, la versión mínima.
        if version == "2.0.0.0" && let Some((_, t)) = [(b"UILR", "2024"), (b"PSEM", "2023.2"), (b"FEAT", "2022.8"), (b"SEQN", "2.3")].into_iter().find(|x| self.partes.contains_key(x.0)) {
            version = format!("{t} o posterior");
        }
        Ok(General { codigo, version, cifras: [v[0], v[1]], nombre, nativo: self.partes.get(b"CODE").is_none_or(|r| r.len() < 8) })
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
        if es(&a.trozo(r, 0, 12)) && let Some(b) = a.leer(r) && let Err(e) = uno(a, r, &b, inf, salida) {
            inf.nota(format!("{r}: {e}"));
        }
    }
}
fn uno(a: &dyn Arbol, r: &str, b: &[u8], inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) -> Res<()> {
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
    // Imágenes: hojas completas y cada sprite recortado. Las hojas pueden ir en archivos aparte.
    let mut hojas: Vec<Option<texturas::Hoja>> = vec![];
    for (k, p) in texturas::buscar(&d).into_iter().enumerate() {
        hojas.push(match protegido(|| texturas::hoja(&b[p..])) {
            Ok(h) => {
                pon(format!("texturas/{k}.png"), match largo_png(&b[p..]).filter(|_| b[p] == 0x89) { Some(n) => b[p..p + n].to_vec(), None => png(h.ancho, h.alto, &h.rgba)? });
                Some(h)
            }
            Err(e) => {
                inf.nota(format!("{base}texturas/{k}: {e}"));
                None
            }
        });
        // Una hoja ocupa hasta 64 MB: solo se guardan mientras quepan.
        if hojas.iter().flatten().map(|h| h.rgba.len()).sum::<usize>() > TOPE {
            hojas.pop();
            hojas.push(None);
        }
    }
    texturas::sprites(&d, &hojas, inf, &mut pon);
    drop(hojas);
    // Sonidos: la sección AUDO los guarda, también en los grupos de sonido aparte; SOND da sus nombres.
    let mut nombres: HashMap<(u32, u32), String> = HashMap::new();
    for p in d.lista(b"SOND") {
        let c = |k: usize| le32(b, p.saturating_add(4 * k)).ok();
        if let (Some(f), Some(g), Some(id)) = (c(3).and_then(|x| d.texto(x)), c(7), c(8)) {
            nombres.entry((g, id)).or_insert(f);
        }
    }
    let mut usados = std::collections::HashSet::new();
    let mut sonidos = |d: &Datos, g: u32, inf: &mut Informe| for (k, p) in d.lista(b"AUDO").iter().enumerate() {
        let Ok(x) = le32(d.b, *p).and_then(|n| tramo(d.b, p + 4, n as usize)) else {
            inf.nota(format!("{base}: sonido {k} fuera del archivo"));
            continue;
        };
        let ext = if x.starts_with(b"RIFF") { ".wav" } else if x.starts_with(b"OggS") { ".ogg" } else { ".bin" };
        let n = nombres.get(&(g, k as u32)).or_else(|| nombres.iter().find(|n| g == 0 && n.0.1 == k as u32 && n.0.0 > 1000).map(|n| n.1)).map(|n| nombre_seguro(n.rsplit_once('.').map_or(n, |x| x.0))).unwrap_or_else(|| if g == 0 { k.to_string() } else { format!("{g}_{k}") });
        let n = if usados.insert(n.to_lowercase()) { n } else { format!("{n}_{g}_{k}") };
        pon(format!("sonidos/{n}{ext}"), x.to_vec());
    };
    sonidos(&d, 0, inf);
    let carpeta = r.rfind('/').map_or("", |i| &r[..=i]);
    for x in a.rutas() {
        let Some(g) = x.strip_prefix(carpeta).and_then(|n| n.strip_prefix("audiogroup")?.strip_suffix(".dat")?.parse::<u32>().ok()) else { continue };
        match a.leer(x).ok_or("no se pudo leer".to_string()).and_then(|b| Datos::abrir(&b).map(|d| sonidos(&d, g, inf))) {
            Ok(()) => {}
            Err(e) => inf.nota(format!("{x}: {e}")),
        }
    }
    if g.nativo {
        inf.nota(format!("{base}: el código está compilado a nativo (YYC): aquí solo quedan los recursos; el código está en el programa del juego"));
        return Ok(());
    }
    let (v, r) = guiones(&d, &g)?;
    if r.malas > 0 {
        inf.nota(format!("{base}: {} de {} funciones de GML quedan en código intermedio, comentado en su sitio", r.malas, r.total));
    }
    v.into_iter().for_each(|(n, t)| pon(n, t.into_bytes()));
    Ok(())
}
/// Funciones traducidas y las que no.
pub struct Recuento {
    pub total: usize,
    pub malas: usize,
    /// Nombre y motivo de cada función sin traducir.
    pub fallos: Vec<String>,
}
static HILOS: lev_comun::Hilos = lev_comun::Hilos::con_pila(32 << 20);

/// Un archivo de GML por guion, evento de objeto o código de sala.
pub fn guiones(d: &Datos, g: &General) -> Res<(Vec<(String, String)>, Recuento)> {
    use rayon::prelude::*;
    let p = bytecode::Programa::abrir(d, g.codigo)?;
    let n = |c: &[u8; 4]| -> Vec<String> { d.lista(c).iter().map(|p| le32(d.b, *p).ok().and_then(|x| d.texto(x)).unwrap_or_default()).collect() };
    let rec = escribe::Recursos {
        objetos: n(b"OBJT"), sprites: n(b"SPRT"), sonidos: n(b"SOND"), salas: n(b"ROOM"), rutas: n(b"PATH"), guiones: n(b"SCPT"), fuentes: n(b"FONT"), sombreadores: n(b"SHDR"), lineas: n(b"TMLN"),
        escapes: g.cifras >= [2, 0],
        nuevas: d.partes.contains_key(b"UILR") || g.cifras >= [2024, 4],
    };
    let nombres: HashMap<String, usize> = p.codigos.iter().enumerate().map(|(k, c)| (c.nombre.clone(), k)).collect();
    let mut hijas: HashMap<(usize, usize), HashMap<usize, usize>> = HashMap::new();
    for (k, c) in p.codigos.iter().enumerate().filter(|c| c.1.inicio > 0) {
        hijas.entry((c.cuerpo.start, c.cuerpo.end)).or_default().insert(c.inicio, k);
    }
    let nada = HashMap::new();
    let padres: Vec<usize> = (0..p.codigos.len()).filter(|k| p.codigos[*k].inicio == 0).collect();
    let v: Vec<(String, String, usize, usize, Vec<String>)> = HILOS.ejecutar(|| padres.par_iter().map(|k| {
        let c = &p.codigos[*k];
        let h = hijas.get(&(c.cuerpo.start, c.cuerpo.end)).unwrap_or(&nada);
        let (t, a, b, f) = un_codigo(&p, *k, h, &nombres, &rec);
        (camino(&c.nombre, &rec.objetos), t, a, b, f)
    }).collect())?;
    let r = Recuento { total: v.iter().map(|x| x.2).sum(), malas: v.iter().map(|x| x.3).sum(), fallos: v.iter().flat_map(|x| x.4.iter().cloned()).collect() };
    Ok((v.into_iter().map(|x| (x.0, x.1)).collect(), r))
}
fn un_codigo(p: &bytecode::Programa, k: usize, hijas: &HashMap<usize, usize>, nombres: &HashMap<String, usize>, rec: &escribe::Recursos) -> (String, usize, usize, Vec<String>) {
    let ins = match p.instrucciones(&p.codigos[k]) {
        Ok(v) => v,
        Err(e) => return (format!("/* No se pudo leer el código intermedio: {} */\n", e.replace("*/", "* /")), 1 + hijas.len(), 1 + hijas.len(), vec![format!("{}: {e}", p.codigos[k].nombre)]),
    };
    let mut f = eleva::Funcion::nueva(&ins, hijas, nombres);
    let mut cuerpos = HashMap::new();
    cuerpos.insert(k, escribe::Cuerpo { s: f.sentencias(0, ins.len()), ini: 0, fin: ins.len() });
    let en: HashMap<usize, usize> = ins.iter().enumerate().map(|(i, x)| (x.pos, i)).collect();
    let mut orden: Vec<_> = hijas.iter().collect();
    orden.sort_unstable();
    for (pos, k) in orden {
        // La función va entre un salto que la esquiva y el destino de ese salto.
        let rango = en.get(pos).and_then(|i| match ins[i.checked_sub(1)?].op { bytecode::Op::Salta(d) => Some((*i, en.get(&d).copied().unwrap_or(ins.len()))), _ => None }).filter(|r| r.1 > r.0);
        let c = match rango {
            Some((i, j)) => escribe::Cuerpo { s: f.sentencias(i, j), ini: i, fin: j },
            None => escribe::Cuerpo { s: Err("no se encuentra su final".into()), ini: 0, fin: 0 },
        };
        cuerpos.insert(*k, c);
    }
    let mut fallos: Vec<String> = cuerpos.iter().filter_map(|(k, c)| c.s.as_ref().err().map(|e| format!("{}: {e}", p.codigos[*k].nombre))).collect();
    fallos.sort_unstable();
    let t = escribe::Escribe::nuevo(rec, &p.codigos, &cuerpos, &ins).cuerpo(k, 0);
    (t, cuerpos.len(), fallos.len(), fallos)
}
/// Dónde se guarda cada código: `objetos/oJugador/Step_0.gml`, `guiones/mover.gml`…
fn camino(n: &str, objetos: &[String]) -> String {
    const EVENTOS: [&str; 15] = ["PreCreate", "Create", "Destroy", "CleanUp", "Step", "Alarm", "Collision", "Mouse", "KeyPress", "KeyRelease", "Keyboard", "Gesture", "Trigger", "Other", "Draw"];
    let t = if let Some(o) = n.strip_prefix("gml_Object_") {
        match EVENTOS.iter().filter_map(|e| o.rfind(&format!("_{e}_"))).max() {
            Some(i) => {
                // Las versiones antiguas nombran la colisión con el número del otro objeto.
                let e = &o[i + 1..];
                let otro = e.strip_prefix("Collision_").and_then(|n| objetos.get(n.parse::<usize>().ok()?)).map(|n| format!("Collision_{n}"));
                format!("objetos/{}/{}", nombre_seguro(&o[..i]), nombre_seguro(otro.as_deref().unwrap_or(e)))
            }
            None => format!("objetos/{}", nombre_seguro(o)),
        }
    } else if let Some(s) = n.strip_prefix("gml_GlobalScript_").or(n.strip_prefix("gml_Script_")) {
        format!("guiones/{}", nombre_seguro(s))
    } else if let Some(s) = n.strip_prefix("gml_Room") {
        format!("salas/{}", nombre_seguro(s.trim_start_matches('_')))
    } else {
        format!("otros/{}", nombre_seguro(n))
    };
    format!("codigo/{t}.gml")
}
