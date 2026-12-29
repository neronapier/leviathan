//! Archivos objeto (ELF `.o`, COFF `.obj` y Mach-O `.o`). Hace de enlazador mínimo: coloca las secciones,
//! da a cada símbolo externo una dirección sintética propia y aplica las reubicaciones.

use crate::carga::{Carga, seccion_dwarf};
use crate::elf::es_trozo;
use crate::lectura::u32;
use crate::modelo::*;
use object::{Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationKind as K, RelocationTarget, SectionFlags, SectionIndex, SectionKind, SymbolIndex, SymbolKind};
use rustc_hash::FxHashMap;
use std::borrow::Cow;

const BASE: u64 = 0x10000;

struct Buf {
    nombre: String,
    dir: u64,
    datos: Vec<u8>,
    tam: u64,
    permisos: Option<(bool, bool, bool)>,
    dwarf: Option<&'static str>,
}

/// Qué escribe una reubicación.
#[derive(Clone, Copy, PartialEq)]
enum Forma {
    /// Entero de tantos bytes.
    Entero(u8),
    Rama26,
    Rama19,
    Rama14,
    Pagina21,
    Relativo21,
    Bajo12,
}

pub fn cargar<'a>(c: &mut Carga<'a>, b: &'a [u8]) -> Result<(), String> {
    let f = object::File::parse(b).map_err(|e| format!("objeto ilegible: {e}"))?;
    if !f.is_little_endian() {
        return Err("objeto big endian: arquitectura no admitida".into());
    }
    let formato = f.format();
    let (formato, windows, apple) = match formato {
        object::BinaryFormat::Elf => (Formato::Elf, false, false),
        object::BinaryFormat::Coff => (Formato::Coff, true, false),
        object::BinaryFormat::MachO => (Formato::MachO, false, true),
        _ => return Err("formato de objeto no admitido".into()),
    };
    use object::Architecture as A;
    (c.bin.arquitectura, c.bin.abi) = match f.architecture() {
        A::X86_64 => (Arquitectura::X86_64, if windows { Abi::Win64 } else { Abi::SysV }),
        A::I386 => (Arquitectura::X86, if windows { Abi::Win32 } else { Abi::SysV32 }),
        A::Aarch64 if windows => (Arquitectura::Arm64, Abi::WinArm64),
        A::Aarch64 if apple => (Arquitectura::Arm64, Abi::AppleArm64),
        A::Aarch64 => (Arquitectura::Arm64, Abi::Aapcs64),
        a => return Err(format!("objeto de arquitectura no admitida ({a:?})")),
    };
    c.bin.formato = formato;
    c.bin.clase = Clase::Objeto;
    c.bin.base = BASE;
    c.punteros_precisos = true;

    let mut bufs: Vec<Buf> = vec![];
    let mut por_indice: FxHashMap<usize, usize> = FxHashMap::default();
    let mut fin = BASE;
    let mut presupuesto = b.len() as u64 * 4 + (16 << 20);
    let limite = (b.len() as u64).saturating_mul(20).max(64 << 20);
    for s in f.sections() {
        let nombre = s.name().unwrap_or("?").to_string();
        let dwarf = seccion_dwarf(&nombre);
        let permisos = if dwarf.is_some() { None } else { permisos(&s) };
        if permisos.is_none() && dwarf.is_none() {
            continue;
        }
        let datos: Cow<[u8]> = if dwarf.is_some() {
            match s.compressed_data() {
                Ok(d) if d.uncompressed_size <= limite => d.decompress().unwrap_or_default(),
                _ => Cow::Borrowed(&[]),
            }
        } else {
            Cow::Borrowed(s.data().unwrap_or(&[]))
        };
        if datos.len() as u64 > presupuesto {
            c.nota(format!("sección {nombre} omitida: el archivo repite sus bytes"));
            continue;
        }
        presupuesto -= datos.len() as u64;
        let tam = s.size().max(datos.len() as u64);
        let dir = if permisos.is_none() {
            0
        } else if apple {
            BASE.saturating_add(s.address())
        } else {
            fin.checked_next_multiple_of(s.align().clamp(1, 1 << 16).max(16)).ok_or("objeto demasiado grande")?
        };
        if permisos.is_some() {
            fin = fin.max(dir.checked_add(tam).filter(|f| *f < 1 << 40).ok_or("sección de objeto desmesurada")?);
        }
        por_indice.insert(s.index().0, bufs.len());
        bufs.push(Buf { nombre, dir, datos: datos.into_owned(), tam, permisos, dwarf });
    }

    // Símbolos: los no definidos reciben una entrada en la región «externos».
    let mut dirs: FxHashMap<usize, u64> = FxHashMap::default();
    let externos = fin.next_multiple_of(0x1000);
    let mut n_ext = 0u64;
    let mut comunes = vec![];
    for s in f.symbols() {
        let nombre = s.name().unwrap_or("").to_string();
        let dir = if let Some(SectionIndex(i)) = s.section_index() {
            let Some(b) = por_indice.get(&i).map(|i| &bufs[*i]) else { continue };
            let rel = if apple { s.address().wrapping_sub(b.dir.wrapping_sub(BASE)) } else { s.address() };
            let dir = b.dir.wrapping_add(rel);
            if b.permisos.is_some() && rel <= b.tam {
                let x = b.permisos.is_some_and(|p| p.2) && rel < b.tam;
                let etiqueta = nombre.is_empty() || nombre.starts_with(['$', '.']) || (apple && (nombre.starts_with("ltmp") || nombre.starts_with('L')));
                if !etiqueta && !matches!(s.kind(), SymbolKind::Section | SymbolKind::File | SymbolKind::Label) {
                    let es_fun = x && s.kind() == SymbolKind::Text;
                    let fin = dir.checked_add(s.size()).filter(|_| s.size() > 0);
                    if es_fun && es_trozo(&nombre) {
                        c.fragmentos.push(Fragmento { dir, fin, padre: None });
                    } else if es_fun {
                        c.semilla(dir, fin, Origen::Simbolo);
                    }
                    c.simbolo(nombre, dir, s.size(), es_fun, s.is_global());
                }
            }
            dir
        } else if s.is_common() {
            comunes.push((s.index().0, nombre, s.size().clamp(1, 1 << 32)));
            continue;
        } else if s.is_undefined() && !nombre.is_empty() {
            let dir = externos + n_ext * 16;
            n_ext += 1;
            c.importacion(nombre, String::new(), None, Some(dir));
            dir
        } else {
            s.address()
        };
        dirs.insert(s.index().0, dir);
    }
    let mut libre = externos + n_ext * 16;
    if n_ext > 0 {
        c.region("externos", externos, &[], n_ext * 16, (true, false, false));
        c.trampolines.push((externos, libre));
    }
    if !comunes.is_empty() {
        let ini = libre;
        for (i, nombre, tam) in comunes {
            dirs.insert(i, libre);
            c.simbolo(nombre, libre, tam, false, true);
            libre = libre.saturating_add(tam).next_multiple_of(16);
        }
        c.region("COMMON", ini, &[], libre - ini, (true, true, false));
    }
    let got = libre.next_multiple_of(0x1000);
    let mut ranuras: FxHashMap<u64, u64> = FxHashMap::default();
    let mut contenido: Vec<u64> = vec![];
    let ancho = c.bin.arquitectura.bytes_puntero() as u64;
    let externo = externos..externos + n_ext * 16;

    for s in f.sections() {
        let Some(&i) = por_indice.get(&s.index().0) else { continue };
        let (base_sec, es_codigo) = (bufs[i].dir, bufs[i].permisos.is_some_and(|p| p.2));
        for (pos, r) in s.relocations() {
            let sim = match r.target() {
                RelocationTarget::Symbol(SymbolIndex(n)) => dirs.get(&n).copied(),
                RelocationTarget::Section(SectionIndex(n)) if !apple => por_indice.get(&n).map(|n| bufs[*n].dir),
                RelocationTarget::Section(_) => Some(BASE),
                _ => Some(0),
            };
            let Some(sim) = sim else {
                if bufs[i].permisos.is_some() {
                    c.nota(format!("reubicación de {} a un símbolo sin dirección", bufs[i].nombre));
                }
                continue;
            };
            let p = base_sec.wrapping_add(pos);
            let Some((clase, forma)) = traducir(&r, c.bin.arquitectura) else {
                c.nota(format!("reubicación sin aplicar en {}: {:?}", bufs[i].nombre, r.flags()));
                continue;
            };
            let Some(pos) = usize::try_from(pos).ok() else { continue };
            let implicito = if r.has_implicit_addend() { sumando(&bufs[i].datos, pos, forma) } else { Some(0) };
            let Some(implicito) = implicito else {
                c.nota(format!("reubicación fuera de {}", bufs[i].nombre));
                continue;
            };
            let mut a = r.addend().wrapping_add(implicito) as u64;
            if let RelocationFlags::MachO { r_type, r_pcrel: true, .. } = r.flags() {
                if c.bin.arquitectura != Arquitectura::Arm64 && matches!(r_type.0, 6..=8) {
                    a = (implicito as u64).wrapping_sub(4);
                }
                if matches!(r.target(), RelocationTarget::Section(_)) {
                    continue; // El desplazamiento uniforme conserva las distancias.
                }
            }
            let resta = r.subtractor().and_then(|SymbolIndex(n)| dirs.get(&n).copied()).unwrap_or(0);
            let mut ranura = || {
                let n = contenido.len() as u64;
                let d = *ranuras.entry(sim).or_insert(got + n * ancho);
                if d == got + n * ancho {
                    contenido.push(if externo.contains(&sim) { 0 } else { sim });
                }
                d
            };
            let v = match clase {
                K::Absolute => sim.wrapping_add(a).wrapping_sub(resta),
                K::Relative | K::PltRelative => sim.wrapping_add(a).wrapping_sub(p),
                K::GotRelative => ranura().wrapping_add(a).wrapping_sub(p),
                K::Got => match forma {
                    Forma::Entero(_) => ranura().wrapping_add(a).wrapping_sub(got),
                    _ => ranura().wrapping_add(a),
                },
                K::GotBaseRelative => got.wrapping_add(a).wrapping_sub(p),
                K::GotBaseOffset => sim.wrapping_add(a).wrapping_sub(got),
                K::ImageOffset => sim.wrapping_add(a).wrapping_sub(BASE),
                K::SectionOffset => match r.target() {
                    RelocationTarget::Symbol(SymbolIndex(n)) => f.symbol_by_index(SymbolIndex(n)).map(|s| s.address()).unwrap_or(0).wrapping_add(a),
                    _ => a,
                },
                _ => continue,
            };
            if !escribir(&mut bufs[i].datos, pos, p, v, forma) {
                c.nota(format!("reubicación fuera de {}", bufs[i].nombre));
                continue;
            }
            if clase == K::Absolute && resta == 0 && !es_codigo && bufs[i].permisos.is_some() && !externo.contains(&v) {
                c.punteros.push(v);
            }
            if clase == K::Absolute && externo.contains(&v) && bufs[i].permisos.is_some() && !es_codigo
                && let Some(x) = c.bin.importaciones.get_mut(((v - externos) / 16) as usize)
            {
                x.ranura.get_or_insert(p);
            }
        }
    }
    if !contenido.is_empty() {
        let mut d = vec![];
        for v in &contenido {
            d.extend_from_slice(&v.to_le_bytes()[..ancho as usize]);
        }
        let mut pares: Vec<_> = ranuras.into_iter().collect();
        pares.sort_unstable();
        for (sim, r) in pares {
            if externo.contains(&sim) {
                c.bin.importaciones[((sim - externos) / 16) as usize].ranura = Some(r);
            }
        }
        c.region("got", got, &d, d.len() as u64, (true, true, false));
        c.got = Some(got);
    }
    for b in bufs {
        if let Some(n) = b.dwarf {
            c.depuracion.entry(n).or_insert(Cow::Owned(b.datos));
        } else if let Some(p) = b.permisos {
            if matches!(b.nombre.as_str(), ".eh_frame" | "__eh_frame") {
                c.eh_frame.push((b.dir, b.tam));
            }
            c.region(b.nombre, b.dir, &b.datos, b.tam, p);
        }
    }
    c.ordenar_regiones();
    Ok(())
}

fn permisos(s: &object::Section) -> Option<(bool, bool, bool)> {
    match s.flags() {
        SectionFlags::Elf { sh_flags, .. } => {
            let m: u64 = sh_flags.0;
            (m & 2 != 0).then_some((true, m & 1 != 0, m & 4 != 0))
        }
        SectionFlags::Coff { characteristics } => {
            let m: u32 = characteristics.0;
            // Ni informativas, ni descartables, ni excluidas de la imagen.
            (m & 0x0200_0a00 == 0).then_some((m & 0x4000_0000 != 0, m & 0x8000_0000 != 0, m & 0x2000_0020 != 0))
        }
        _ => match s.kind() {
            SectionKind::Text => Some((true, false, true)),
            SectionKind::Debug | SectionKind::Metadata | SectionKind::Other | SectionKind::Linker => None,
            SectionKind::ReadOnlyData | SectionKind::ReadOnlyString | SectionKind::ReadOnlyDataWithRel => Some((true, false, false)),
            _ => Some((true, true, false)),
        },
    }
}

fn traducir(r: &object::Relocation, m: Arquitectura) -> Option<(K, Forma)> {
    use Forma::*;
    let e8 = Entero(8);
    let e4 = Entero(4);
    if m == Arquitectura::Arm64 {
        return Some(match r.flags() {
            RelocationFlags::Elf { r_type } => match r_type.0 {
                257 => (K::Absolute, e8),
                258 => (K::Absolute, e4),
                259 => (K::Absolute, Entero(2)),
                260 => (K::Relative, e8),
                261 | 314 => (K::Relative, e4),
                262 => (K::Relative, Entero(2)),
                274 => (K::Relative, Relativo21),
                275 | 276 => (K::Absolute, Pagina21),
                277 | 278 | 284..=286 | 299 => (K::Absolute, Bajo12),
                279 => (K::Relative, Rama14),
                280 => (K::Relative, Rama19),
                282 | 283 => (K::Relative, Rama26),
                311 => (K::Got, Pagina21),
                312 => (K::Got, Bajo12),
                _ => return None,
            },
            RelocationFlags::Coff { typ } => match typ.0 {
                1 => (K::Absolute, e4),
                2 => (K::ImageOffset, e4),
                3 => (K::Relative, Rama26),
                4 => (K::Absolute, Pagina21),
                5 => (K::Relative, Relativo21),
                6 | 7 => (K::Absolute, Bajo12),
                8 => (K::SectionOffset, e4),
                0xd => (K::SectionIndex, Entero(2)),
                0xe => (K::Absolute, e8),
                0xf => (K::Relative, Rama19),
                0x10 => (K::Relative, Rama14),
                0x11 => (K::Relative, e4),
                _ => return None,
            },
            RelocationFlags::MachO { r_type, r_length, r_pcrel } => match r_type.0 {
                0 => (K::Absolute, Entero(1 << r_length.min(3))),
                2 => (K::Relative, Rama26),
                3 => (K::Absolute, Pagina21),
                4 => (K::Absolute, Bajo12),
                5 => (K::Got, Pagina21),
                6 => (K::Got, Bajo12),
                7 if r_pcrel => (K::GotRelative, Entero(1 << r_length.min(3))),
                _ => return None,
            },
            _ => return None,
        });
    }
    let n = match r.size() {
        0 => return (r.kind() == K::None).then_some((K::None, e4)),
        n => Entero(n / 8),
    };
    match (r.kind(), r.flags()) {
        (K::Unknown, RelocationFlags::MachO { r_type, r_pcrel: true, .. }) if m == Arquitectura::X86_64 && matches!(r_type.0, 6..=8) => Some((K::Relative, e4)),
        (K::Unknown, RelocationFlags::MachO { r_pcrel: true, .. }) if m == Arquitectura::X86 => Some((K::Relative, n)),
        (K::Unknown, _) => None,
        (k, _) => Some((k, n)),
    }
}

/// Sumando guardado en el propio lugar de la reubicación.
fn sumando(d: &[u8], p: usize, f: Forma) -> Option<i64> {
    if let Forma::Entero(n) = f {
        let t = d.get(p..p.checked_add(n.min(8) as usize)?)?;
        let v = t.iter().rev().fold(0u64, |v, b| v << 8 | u64::from(*b));
        let q = 64 - 8 * u32::from(n.clamp(1, 8));
        return Some(((v << q) as i64) >> q);
    }
    let i = u32(d, p)?;
    Some(match f {
        Forma::Rama26 => i64::from((i << 6) as i32 >> 4),
        Forma::Pagina21 | Forma::Relativo21 => {
            let v = (i >> 5 & 0x7_ffff) << 2 | (i >> 29 & 3);
            i64::from((v << 11) as i32 >> 11)
        }
        Forma::Bajo12 => i64::from((i >> 10 & 0xfff) << escala(i)),
        Forma::Rama19 => i64::from((i << 8) as i32 >> 13 << 2),
        Forma::Rama14 => i64::from((i << 13) as i32 >> 18 << 2),
        Forma::Entero(_) => 0,
    })
}

/// Escala del inmediato de 12 bits: cero en ADD, el tamaño del acceso en LDR y STR.
fn escala(i: u32) -> u32 {
    if i & 0x3b00_0000 != 0x3900_0000 {
        return 0;
    }
    match i >> 30 {
        0 if i & 0x0480_0000 == 0x0480_0000 => 4,
        n => n,
    }
}

fn escribir(d: &mut [u8], p: usize, dir: u64, v: u64, f: Forma) -> bool {
    if let Forma::Entero(n) = f {
        let n = n.min(8) as usize;
        let Some(t) = p.checked_add(n).and_then(|q| d.get_mut(p..q)) else { return false };
        t.copy_from_slice(&v.to_le_bytes()[..n]);
        return true;
    }
    let Some(i) = u32(d, p) else { return false };
    let v32 = v as u32;
    let en21 = |x: u32| i & 0x9f00_001f | (x & 3) << 29 | (x >> 2 & 0x7_ffff) << 5;
    let n = match f {
        Forma::Rama26 => i & 0xfc00_0000 | v32 >> 2 & 0x03ff_ffff,
        Forma::Rama19 => i & 0xff00_001f | (v32 >> 2 & 0x7_ffff) << 5,
        Forma::Rama14 => i & 0xfff8_001f | (v32 >> 2 & 0x3fff) << 5,
        Forma::Pagina21 => en21(((v >> 12).wrapping_sub(dir >> 12)) as u32),
        Forma::Relativo21 => en21(v32),
        Forma::Bajo12 => i & 0xffc0_03ff | ((v32 & 0xfff) >> escala(i)) << 10,
        Forma::Entero(_) => i,
    };
    d[p..p + 4].copy_from_slice(&n.to_le_bytes());
    true
}
