//! Mach-O enlazado, de 32 y 64 bits, y archivos universales.

use crate::carga::Carga;
use crate::elf::secciones_dwarf;
use crate::lectura::{cadena, trozo, u16, u32, u64};
use crate::modelo::*;
use object::LittleEndian as LE;
use object::read::macho::{DyldChainedFixups, Fixup};

/// Elige una arquitectura del universal: x86-64 si está, si no ARM64 y después i386.
pub fn elegir<'a>(c: &mut Carga, b: &'a [u8]) -> Result<Option<&'a [u8]>, String> {
    let be = |p: usize| crate::lectura::arr(b, p).map(u32::from_be_bytes);
    let ancho = match be(0) {
        Some(0xcafe_babe) => 20,
        Some(0xcafe_babf) => 32,
        _ => return Ok(None),
    };
    let n = be(4).unwrap_or(0);
    // 0xCAFEBABE también abre las clases de Java, donde este campo es la versión.
    if n == 0 || n > 30 {
        return Err("no es un Mach-O universal (¿clase de Java?)".into());
    }
    let mut partes = vec![];
    for i in 0..n as usize {
        let p = 8 + i * ancho;
        let Some(cpu) = be(p) else { break };
        let (pos, tam) = if ancho == 20 {
            (be(p + 8).unwrap_or(0).into(), be(p + 12).unwrap_or(0).into())
        } else {
            let b64 = |p| crate::lectura::arr(b, p).map(u64::from_be_bytes).unwrap_or(0);
            (b64(p + 8), b64(p + 16))
        };
        partes.push((cpu, trozo(b, pos, tam)));
    }
    let nombres: Vec<_> = partes.iter().map(|p| nombre_cpu(p.0)).collect();
    for cpu in [0x0100_0007, 0x0100_000c, 7] {
        if let Some(p) = partes.iter().find(|p| p.0 == cpu && !p.1.is_empty()) {
            c.nota(format!("binario universal ({}): se analiza {}", nombres.join(", "), nombre_cpu(cpu)));
            return Ok(Some(p.1));
        }
    }
    Err(format!("binario universal sin arquitectura admitida ({})", nombres.join(", ")))
}

fn nombre_cpu(c: u32) -> String {
    match c {
        0x0100_0007 => "x86_64".into(),
        0x0100_000c => "arm64".into(),
        7 => "i386".into(),
        12 => "arm".into(),
        _ => format!("cpu {c:#x}"),
    }
}

pub fn es_objeto(b: &[u8]) -> bool {
    u32(b, 12) == Some(1)
}

struct Seg {
    nombre: String,
    dir: u64,
    tam: u64,
    pos: u64,
    en_archivo: u64,
}

fn nombre16(b: &[u8], p: usize) -> String {
    let t = trozo(b, p as u64, 16);
    String::from_utf8_lossy(&t[..t.iter().position(|c| *c == 0).unwrap_or(t.len())]).into_owned()
}

pub fn cargar<'a>(c: &mut Carga<'a>, b: &'a [u8]) -> Result<(), String> {
    let es64 = u32(b, 0) == Some(0xfeed_facf);
    c.bin.formato = Formato::MachO;
    (c.bin.arquitectura, c.bin.abi) = match u32(b, 4) {
        Some(0x0100_0007) => (Arquitectura::X86_64, Abi::SysV),
        Some(7) => (Arquitectura::X86, Abi::SysV32),
        Some(0x0100_000c) => (Arquitectura::Arm64, Abi::AppleArm64),
        m => return Err(format!("Mach-O de arquitectura no admitida ({})", nombre_cpu(m.unwrap_or(0)))),
    };
    c.bin.clase = if u32(b, 12) == Some(2) { Clase::Ejecutable } else { Clase::Biblioteca };
    let (n, total) = (u32(b, 16).unwrap_or(0), u32(b, 20).unwrap_or(0) as usize);
    let palabra = |p: usize| if es64 { u64(b, p) } else { u32(b, p).map(u64::from) };
    let mut p: usize = if es64 { 32 } else { 28 };
    let limite = p.saturating_add(total).min(b.len());
    let (mut ordenes, mut segs, mut bibs) = (vec![], vec![], vec![]);
    for _ in 0..n {
        let (Some(t), Some(l)) = (u32(b, p), u32(b, p + 4)) else { break };
        let l = l as usize;
        if l < 8 || p + l > limite {
            c.nota("órdenes de carga truncadas");
            break;
        }
        ordenes.push((t, p));
        match t {
            0x19 | 1 => {
                let v = |i: usize| palabra(p + 24 + i * if es64 { 8 } else { 4 }).unwrap_or(0);
                let q = p + 24 + 4 * if es64 { 8 } else { 4 };
                let prot = u32(b, q + 4).unwrap_or(0);
                let s = Seg { nombre: nombre16(b, p + 8), dir: v(0), tam: v(1), pos: v(2), en_archivo: v(3) };
                segmento(c, b, es64, &s, prot, q + 16, u32(b, q + 8).unwrap_or(0), p + l);
                segs.push(s);
            }
            0xc | 0x8000_0018 | 0x8000_001f | 0x20 | 0x8000_0023 => {
                let d = u32(b, p + 8).unwrap_or(0) as usize;
                bibs.push(cadena(&b[..p + l], p.saturating_add(d)).unwrap_or_default());
            }
            _ => {}
        }
        p += l;
    }
    if segs.is_empty() {
        return Err("Mach-O sin segmentos".into());
    }
    c.ordenar_regiones();
    let base = segs.iter().find(|s| s.nombre == "__TEXT").map_or(segs[0].dir, |s| s.dir);
    c.bin.base = base;
    let bib = |ord: i64| match ord {
        1.. => bibs.get(ord as usize - 1).cloned().unwrap_or_default(),
        _ => String::new(),
    };

    for &(t, p) in &ordenes {
        let v = |i: usize| u32(b, p + 8 + 4 * i).unwrap_or(0);
        let datos = |i: usize| trozo(b, v(i).into(), v(i + 1).into());
        match t {
            2 => simbolos(c, b, es64, v(0), v(1), v(2), v(3)),
            // LC_FUNCTION_STARTS
            0x26 => {
                let (d, mut q, mut dir) = (datos(0), 0, base);
                while let Some(x) = crate::lectura::uleb(d, &mut q).filter(|x| *x != 0) {
                    dir = dir.wrapping_add(x);
                    c.semilla(dir, None, Origen::FunctionStarts);
                }
            }
            0x8000_0028 => {
                let e = base.wrapping_add(u64(b, p + 8).unwrap_or(0));
                c.bin.entrada = Some(e);
                c.semilla(e, None, Origen::Entrada);
            }
            // LC_UNIXTHREAD: el contador de programa dentro del estado de los registros.
            5 => {
                let e = match c.bin.arquitectura {
                    Arquitectura::X86_64 => u64(b, p + 16 + 16 * 8),
                    Arquitectura::Arm64 => u64(b, p + 16 + 32 * 8),
                    Arquitectura::X86 => u32(b, p + 16 + 10 * 4).map(u64::from),
                    _ => None,
                };
                if let Some(e) = e.filter(|e| *e != 0) {
                    c.bin.entrada = Some(e);
                    c.semilla(e, None, Origen::Entrada);
                }
            }
            0x22 | 0x8000_0022 => {
                rebases(c, datos(0), &segs);
                for i in [2, 4, 6] {
                    binds(c, datos(i), &segs, &bib, i == 6);
                }
                exportaciones(c, datos(8), base);
            }
            0x8000_0033 => exportaciones(c, datos(0), base),
            0x8000_0034 => {
                if let Err(e) = encadenadas(c, b, datos(0), &segs, base, &bib) {
                    c.nota(format!("correcciones encadenadas dañadas: {e}"));
                }
            }
            _ => {}
        }
    }
    c.punteros_precisos = ordenes.iter().any(|o| matches!(o.0, 0x22 | 0x8000_0022 | 0x8000_0034));
    inicializadores(c, base);
    let e: Vec<_> = c.bin.regiones.iter().filter(|r| r.nombre == "__eh_frame").map(|r| (r.dir, r.tam)).collect();
    c.eh_frame = e;
    secciones_dwarf(c, b);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn segmento(c: &mut Carga, b: &[u8], es64: bool, s: &Seg, prot: u32, mut q: usize, n: u32, fin: usize) {
    if s.nombre == "__PAGEZERO" || s.nombre == "__LINKEDIT" || (prot == 0 && s.en_archivo == 0) {
        return;
    }
    let (r, w, x) = (prot & 1 != 0, prot & 2 != 0, prot & 4 != 0);
    let mut secs = vec![];
    for _ in 0..n {
        let paso = if es64 { 80 } else { 68 };
        if q + paso > fin {
            break;
        }
        let (dir, tam) = if es64 { (u64(b, q + 32), u64(b, q + 40)) } else { (u32(b, q + 32).map(u64::from), u32(b, q + 36).map(u64::from)) };
        let marcas = u32(b, q + if es64 { 64 } else { 56 }).unwrap_or(0);
        secs.push((dir.unwrap_or(0), tam.unwrap_or(0), nombre16(b, q), marcas));
        q += paso;
    }
    secs.sort();
    let (mut p, tope) = (s.dir, s.dir.saturating_add(s.tam));
    let tramo = |c: &mut Carga, nombre: String, a: u64, z: u64, x: bool, cero: bool| {
        let d = a - s.dir;
        let datos = if cero { &[][..] } else { trozo(b, s.pos.saturating_add(d), s.en_archivo.saturating_sub(d).min(z - a)) };
        c.region(nombre, a, datos, z - a, (r, w, x));
    };
    for (dir, tam, nombre, marcas) in secs {
        let Some(z) = dir.checked_add(tam).filter(|z| *z <= tope && dir >= p && tam > 0) else { continue };
        if dir > p {
            tramo(c, format!("{}+{:x}", s.nombre, p - s.dir), p, dir, false, false);
        }
        let es_codigo = x && marcas & 0x8000_0400 != 0;
        if es_codigo && matches!(marcas & 0xff, 8) {
            c.trampolines.push((dir, z));
        }
        if x && matches!(nombre.as_str(), "__stub_helper") {
            c.no_codigo.push((dir, z));
        }
        tramo(c, nombre, dir, z, es_codigo, matches!(marcas & 0xff, 1 | 0xc | 0x12));
        p = z;
    }
    if p < tope {
        tramo(c, format!("{}+{:x}", s.nombre, p - s.dir), p, tope, x && p == s.dir, false);
    }
}

fn simbolos(c: &mut Carga, b: &[u8], es64: bool, pos: u32, n: u32, textos: u32, largo: u32) {
    let paso = if es64 { 16 } else { 12 };
    let textos = trozo(b, textos.into(), largo.into());
    for s in trozo(b, pos.into(), u64::from(n) * paso).chunks_exact(paso as usize) {
        let (tipo, seccion) = (s[4], s[5]);
        // Definidos en una sección y que no sean STAB.
        if tipo & 0xe0 != 0 || tipo & 0x0e != 0x0e || seccion == 0 {
            continue;
        }
        let dir = if es64 { u64(s, 8).unwrap_or(0) } else { u32(s, 8).unwrap_or(0).into() };
        let Some(nombre) = cadena(textos, u32(s, 0).unwrap_or(0) as usize).filter(|n| !n.is_empty()) else { continue };
        let es = c.bin.es_codigo(dir) && !matches!(nombre.as_str(), "__mh_execute_header" | "__mh_dylib_header");
        // N_ALT_ENTRY: otra entrada de la función anterior.
        let alterna = u16(s, 6).unwrap_or(0) & 0x200 != 0;
        if es && !alterna {
            if crate::elf::es_trozo(&nombre) {
                c.fragmentos.push(Fragmento { dir, fin: None, padre: None });
            } else {
                c.semilla(dir, None, Origen::Simbolo);
            }
        }
        c.simbolo(nombre, dir, 0, es && !alterna, tipo & 1 != 0);
    }
}

fn exportaciones(c: &mut Carga, d: &[u8], base: u64) {
    // Recorrido del árbol de prefijos con pila explícita y sin repetir nodos.
    let mut vistos = rustc_hash::FxHashSet::default();
    let mut pila = vec![(0usize, String::new())];
    let mut bytes = 0usize;
    while let Some((n, prefijo)) = pila.pop() {
        if !vistos.insert(n) || bytes > d.len().saturating_mul(64) {
            continue;
        }
        let mut p = n;
        let r = (|| {
            let l = crate::lectura::uleb(d, &mut p)? as usize;
            let hijos = p.checked_add(l)?;
            if l > 0 {
                let marcas = crate::lectura::uleb(d, &mut p)?;
                if marcas & 8 == 0 && marcas & 3 != 2 {
                    let dir = base.wrapping_add(crate::lectura::uleb(d, &mut p)?);
                    let es = c.bin.es_codigo(dir) && marcas & 3 == 0;
                    if es {
                        c.semilla(dir, None, Origen::Exportacion);
                    }
                    if c.bin.region(dir).is_some() && !prefijo.starts_with("__mh_") {
                        c.simbolo(prefijo.clone(), dir, 0, es, true);
                    }
                }
            }
            p = hijos;
            let k = *d.get(p)?;
            p += 1;
            for _ in 0..k {
                let t = d.get(p..)?;
                let l = t.iter().take(4096).position(|c| *c == 0)?;
                let nombre = prefijo.clone() + &String::from_utf8_lossy(&t[..l]);
                p += l + 1;
                bytes += nombre.len();
                pila.push((crate::lectura::uleb(d, &mut p)? as usize, nombre));
            }
            Some(())
        })();
        if r.is_none() && !d.is_empty() {
            c.nota("árbol de exportaciones dañado");
        }
    }
}

fn rebases(c: &mut Carga, d: &[u8], segs: &[Seg]) {
    let ancho = c.bin.arquitectura.bytes_puntero() as u64;
    let (mut p, mut dir) = (0, 0u64);
    // Cada puntero ocupa sitio en la imagen: más correcciones que palabras delata un flujo falso.
    let mut quedan = segs.iter().map(|s| s.en_archivo / ancho).fold(0u64, |a, b| a.saturating_add(b));
    let mut uno = |c: &mut Carga, dir: u64| {
        quedan = quedan.saturating_sub(1);
        c.punteros.extend(c.bin.puntero(dir));
        quedan > 0
    };
    while let Some(&o) = d.get(p) {
        p += 1;
        let i = u64::from(o & 15);
        let mut leer = || crate::lectura::uleb(d, &mut p);
        let (veces, salto) = match o & 0xf0 {
            0x00 => break,
            0x10 => continue,
            0x20 => {
                let Some(x) = leer() else { break };
                dir = segs.get(i as usize).map_or(0, |s| s.dir).wrapping_add(x);
                continue;
            }
            0x30 => {
                let Some(x) = leer() else { break };
                dir = dir.wrapping_add(x);
                continue;
            }
            0x40 => {
                dir = dir.wrapping_add(i * ancho);
                continue;
            }
            0x50 => (i, ancho),
            0x60 => (leer().unwrap_or(0), ancho),
            0x70 => (1, leer().unwrap_or(0).wrapping_add(ancho)),
            0x80 => {
                let n = leer().unwrap_or(0);
                (n, leer().unwrap_or(0).wrapping_add(ancho))
            }
            _ => break,
        };
        for _ in 0..veces {
            if !uno(c, dir) {
                return c.nota("demasiadas correcciones de base");
            }
            dir = dir.wrapping_add(salto);
        }
    }
}

fn binds(c: &mut Carga, d: &[u8], segs: &[Seg], bib: &dyn Fn(i64) -> String, perezoso: bool) {
    let ancho = c.bin.arquitectura.bytes_puntero() as u64;
    let (mut p, mut dir, mut ord, mut nombre) = (0, 0u64, 0i64, String::new());
    let mut quedan = segs.iter().map(|s| s.en_archivo / ancho).fold(0u64, |a, b| a.saturating_add(b));
    while let Some(&o) = d.get(p) {
        p += 1;
        let i = u64::from(o & 15);
        let mut leer = || crate::lectura::uleb(d, &mut p);
        let (veces, salto) = match o & 0xf0 {
            0x00 if perezoso => continue,
            0x00 => break,
            0x10 => {
                ord = i as i64;
                continue;
            }
            0x20 => {
                ord = leer().unwrap_or(0) as i64;
                continue;
            }
            0x30 => {
                ord = if i == 0 { 0 } else { i as i64 - 16 };
                continue;
            }
            0x40 => {
                let Some(n) = cadena(d, p) else { break };
                p += d[p..].iter().position(|c| *c == 0).unwrap_or(0) + 1;
                nombre = n;
                continue;
            }
            0x50 => continue,
            0x60 => {
                if crate::lectura::sleb(d, &mut p).is_none() {
                    break;
                }
                continue;
            }
            0x70 => {
                dir = segs.get(i as usize).map_or(0, |s| s.dir).wrapping_add(leer().unwrap_or(0));
                continue;
            }
            0x80 => {
                dir = dir.wrapping_add(leer().unwrap_or(0));
                continue;
            }
            0x90 => (1, ancho),
            0xa0 => (1, leer().unwrap_or(0).wrapping_add(ancho)),
            0xb0 => (1, i * ancho + ancho),
            0xc0 => {
                let n = leer().unwrap_or(0);
                (n, leer().unwrap_or(0).wrapping_add(ancho))
            }
            _ => break,
        };
        for _ in 0..veces {
            quedan = quedan.saturating_sub(1);
            if quedan == 0 {
                return c.nota("demasiados enlaces dinámicos");
            }
            if perezoso {
                // Apuntaba a `__stub_helper`, que no es una función.
                c.escribir_puntero(dir, 0);
            }
            if c.bin.region(dir).is_some() {
                c.importacion(nombre.clone(), bib(ord), Some(dir), None);
            }
            dir = dir.wrapping_add(salto);
        }
    }
}

fn encadenadas<'a>(c: &mut Carga, b: &'a [u8], d: &'a [u8], segs: &[Seg], base: u64, bib: &dyn Fn(i64) -> String) -> Result<(), object::read::Error> {
    let f = DyldChainedFixups::parse(LE, d)?;
    let mut nombres = vec![];
    let mut imp = f.imports(LE)?;
    while let Some(i) = imp.next()? {
        nombres.push((String::from_utf8_lossy(&i.name[..i.name.len().min(4096)]).into_owned(), i64::from(i.dylib.0)));
    }
    let mut usados = vec![false; nombres.len()];
    let mut partes = f.segments(LE)?;
    while let Some(s) = partes.next()? {
        let Some(seg) = segs.get(s.index() as usize) else { continue };
        let datos = trozo(b, seg.pos, seg.en_archivo);
        let mut it = s.fixups(LE, base, datos);
        let mut quedan = datos.len() / 4 + 1;
        while let Some((pos, x)) = it.next()? {
            quedan -= 1;
            if quedan == 0 {
                c.nota("cadena de correcciones circular");
                break;
            }
            let dir = seg.dir.wrapping_add(pos);
            match x {
                Fixup::Rebase(r) => {
                    let v = base.wrapping_add(r.target_offset);
                    c.escribir_puntero(dir, v);
                    c.punteros.push(v);
                }
                Fixup::Bind(i) => {
                    c.escribir_puntero(dir, 0);
                    if let Some((n, o)) = nombres.get(i.ordinal as usize) {
                        usados[i.ordinal as usize] = true;
                        c.importacion(n.clone(), bib(*o), Some(dir), None);
                    }
                }
                Fixup::SegmentedRebase(r) => {
                    if let Some(s) = segs.get(r.target_segment_index as usize) {
                        let v = s.dir.wrapping_add(r.target_segment_offset);
                        c.escribir_puntero(dir, v);
                        c.punteros.push(v);
                    }
                }
                Fixup::KernelCacheRebase(_) => c.nota("correcciones de caché del núcleo sin aplicar"),
            }
        }
    }
    for ((n, o), u) in nombres.into_iter().zip(usados) {
        if !u {
            c.importacion(n, bib(o), None, None);
        }
    }
    Ok(())
}

fn inicializadores(c: &mut Carga, base: u64) {
    let ancho = c.bin.arquitectura.bytes_puntero() as u64;
    let mut v = vec![];
    for r in &c.bin.regiones {
        match r.nombre.as_str() {
            "__mod_init_func" | "__mod_term_func" => v.extend((0..r.tam / ancho).map_while(|i| c.bin.puntero(r.dir + i * ancho))),
            "__init_offsets" => v.extend((0..r.tam / 4).map_while(|i| c.bin.u32(r.dir + i * 4)).map(|x| base.wrapping_add(x.into()))),
            _ => {}
        }
    }
    for d in v.into_iter().filter(|d| *d != 0) {
        c.semilla(d, None, Origen::Inicializador);
    }
}
