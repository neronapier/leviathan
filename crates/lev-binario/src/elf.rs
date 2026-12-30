//! ELF ejecutable o biblioteca. La imagen sale de los segmentos y los símbolos dinámicos de `PT_DYNAMIC`,
//! de modo que un archivo sin tabla de secciones se lee igual; las secciones solo aportan nombres y permisos finos.

use crate::carga::{Carga, seccion_dwarf};
use crate::lectura::{Orden, cadena, trozo};
use crate::modelo::*;
use object::{Object, ObjectSection};
use rayon::prelude::*;

struct Seg {
    tipo: u32,
    marcas: u32,
    pos: u64,
    dir: u64,
    en_archivo: u64,
    tam: u64,
}

struct Sec {
    nombre: String,
    tipo: u32,
    marcas: u64,
    dir: u64,
    pos: u64,
    tam: u64,
    enlace: u32,
}

#[derive(Clone)]
struct Sim {
    nombre: String,
    info: u8,
    seccion: u16,
    valor: u64,
    tam: u64,
    version: Option<u16>,
}

struct Elf<'a> {
    b: &'a [u8],
    o: Orden,
    es64: bool,
    segs: Vec<Seg>,
    secs: Vec<Sec>,
}

pub fn es_relocalizable(b: &[u8]) -> bool {
    orden(b).u16(b, 16) == Some(1)
}
fn orden(b: &[u8]) -> Orden {
    Orden { mayor: b.get(5) == Some(&2) }
}

impl<'a> Elf<'a> {
    fn palabra(&self, p: usize) -> Option<u64> {
        if self.es64 { self.o.u64(self.b, p) } else { self.o.u32(self.b, p).map(u64::from) }
    }

    fn leer(b: &'a [u8]) -> Result<Self, String> {
        let es64 = b.get(4) == Some(&2);
        let o = orden(b);
        let mut e = Elf { b, o, es64, segs: vec![], secs: vec![] };
        let corto = || "cabecera ELF truncada".to_string();
        let (ph, sh, resto) = if es64 { (32, 40, 54) } else { (28, 32, 42) };
        let (phoff, shoff) = (e.palabra(ph).ok_or_else(corto)?, e.palabra(sh).ok_or_else(corto)?);
        let campo = |i: usize| o.u16(b, resto + 2 * i).map(usize::from);
        let (phtam, phn, shtam, shn, shstr) =
            (|| Some((campo(0)?, campo(1)?, campo(2)?, campo(3)?, campo(4)?)))().ok_or_else(corto)?;
        for i in 0..phn {
            let Some(p) = usize::try_from(phoff).ok().and_then(|o| o.checked_add(i * phtam)) else { break };
            let s = (|| {
                let tipo = o.u32(b, p)?;
                Some(if es64 {
                    let v = |k| o.u64(b, p + k);
                    Seg { tipo, marcas: o.u32(b, p + 4)?, pos: v(8)?, dir: v(16)?, en_archivo: v(32)?, tam: v(40)? }
                } else {
                    let v = |k| o.u32(b, p + k).map(u64::from);
                    Seg { tipo, marcas: o.u32(b, p + 24)?, pos: v(4)?, dir: v(8)?, en_archivo: v(16)?, tam: v(20)? }
                })
            })();
            match s {
                Some(s) => e.segs.push(s),
                None => break,
            }
        }
        let mut nombres = vec![];
        for i in 0..shn {
            let Some(p) = usize::try_from(shoff).ok().filter(|o| *o != 0).and_then(|o| o.checked_add(i * shtam)) else { break };
            let s = (|| {
                nombres.push(o.u32(b, p)? as usize);
                let tipo = o.u32(b, p + 4)?;
                Some(if es64 {
                    let v = |k| o.u64(b, p + k);
                    Sec { nombre: String::new(), tipo, marcas: v(8)?, dir: v(16)?, pos: v(24)?, tam: v(32)?, enlace: o.u32(b, p + 40)? }
                } else {
                    let v = |k| o.u32(b, p + k).map(u64::from);
                    Sec { nombre: String::new(), tipo, marcas: v(8)?, dir: v(12)?, pos: v(16)?, tam: v(20)?, enlace: o.u32(b, p + 24)? }
                })
            })();
            match s {
                Some(s) => e.secs.push(s),
                None => break,
            }
        }
        if let Some(t) = e.secs.get(shstr).map(|s| trozo(b, s.pos, s.tam)) {
            for (s, n) in e.secs.iter_mut().zip(nombres) {
                s.nombre = cadena(t, n).unwrap_or_default();
            }
        }
        Ok(e)
    }

    /// Bytes del archivo desde una dirección virtual hasta el final de su segmento.
    fn en(&self, dir: u64) -> &'a [u8] {
        self.segs
            .iter()
            .find(|s| s.tipo == 1 && dir >= s.dir && dir - s.dir < s.en_archivo)
            .map(|s| trozo(self.b, s.pos.saturating_add(dir - s.dir), s.en_archivo - (dir - s.dir)))
            .unwrap_or(&[])
    }

    fn simbolo(&self, tabla: &[u8], textos: &[u8], i: usize) -> Option<Sim> {
        let (n, info, seccion, valor, tam);
        if self.es64 {
            let p = i.checked_mul(24)?;
            (n, info, seccion) = (self.o.u32(tabla, p)?, *tabla.get(p + 4)?, self.o.u16(tabla, p + 6)?);
            (valor, tam) = (self.o.u64(tabla, p + 8)?, self.o.u64(tabla, p + 16)?);
        } else {
            let p = i.checked_mul(16)?;
            n = self.o.u32(tabla, p)?;
            (valor, tam) = (u64::from(self.o.u32(tabla, p + 4)?), u64::from(self.o.u32(tabla, p + 8)?));
            (info, seccion) = (*tabla.get(p + 12)?, self.o.u16(tabla, p + 14)?);
        }
        Some(Sim { nombre: cadena(textos, n as usize).unwrap_or_default(), info, seccion, valor, tam, version: None })
    }
}

fn cortar_segmentos(c: &mut Carga, e: &Elf) {
    let mut hay = false;
    for (i, s) in e.segs.iter().enumerate().filter(|(_, s)| s.tipo == 1) {
        hay = true;
        let en_archivo = s.en_archivo.min(s.tam);
        let permisos = (s.marcas & 4 != 0, s.marcas & 2 != 0, s.marcas & 1 != 0);
        let mut secs: Vec<&Sec> = e
            .secs
            .iter()
            .filter(|x| {
                x.marcas & 2 != 0 // ALLOC
                    && x.marcas & 0x400 == 0 // no TLS sin datos: comparte dirección con la siguiente
                    && x.tam > 0
                    && x.dir >= s.dir
                    && x.dir - s.dir < s.tam
                    && x.tam <= s.tam - (x.dir - s.dir)
                    && (x.tipo == 8 || x.pos.checked_sub(s.pos) == Some(x.dir - s.dir))
            })
            .collect();
        secs.sort_by_key(|x| (x.dir, x.tam));
        let mut p = s.dir;
        let fin = s.dir.saturating_add(s.tam);
        let tramo = |c: &mut Carga, nombre: String, a: u64, z: u64, x: bool| {
            let desp = a - s.dir;
            let d = trozo(e.b, s.pos.saturating_add(desp), en_archivo.saturating_sub(desp).min(z - a));
            c.region(nombre, a, d, z - a, (permisos.0, permisos.1, x));
        };
        for x in secs {
            if x.dir < p {
                continue;
            }
            // Entre secciones solo hay relleno o cabeceras: se conserva, pero no como código.
            if x.dir > p {
                tramo(c, format!("seg{i}+{:x}", p - s.dir), p, x.dir, false);
            }
            tramo(c, x.nombre.clone(), x.dir, x.dir.saturating_add(x.tam), permisos.2 && x.marcas & 4 != 0);
            p = x.dir.saturating_add(x.tam);
        }
        if p < fin {
            tramo(c, format!("seg{i}+{:x}", p - s.dir), p, fin, permisos.2 && p == s.dir);
        }
    }
    if !hay {
        c.nota("ELF sin segmentos cargables");
    }
}

pub fn cargar<'a>(c: &mut Carga<'a>, b: &'a [u8]) -> Result<(), String> {
    let e = Elf::leer(b)?;
    c.bin.formato = Formato::Elf;
    let marcas = e.o.u32(b, if e.es64 { 48 } else { 36 }).unwrap_or(0);
    (c.bin.arquitectura, c.bin.abi) = match (e.o.u16(b, 18), e.es64) {
        (Some(62), true) => (Arquitectura::X86_64, Abi::SysV),
        (Some(3), false) => (Arquitectura::X86, Abi::SysV32),
        (Some(183), true) => (Arquitectura::Arm64, Abi::Aapcs64),
        // Los bits 1 y 2 de las marcas dicen qué reales van en registros: ninguno, `float`, `double` o más.
        (Some(243), true) => (Arquitectura::Riscv64, if marcas & 6 == 4 { Abi::Lp64d } else if marcas & 6 == 0 { Abi::Lp64 } else { return Err("RISC-V con un convenio de coma flotante no admitido".into()) }),
        (Some(243), false) => (Arquitectura::Riscv32, if marcas & 6 == 4 { Abi::Ilp32d } else if marcas & 6 == 0 { Abi::Ilp32 } else { return Err("RISC-V con un convenio de coma flotante no admitido".into()) }),
        // Marca del enlazador de que los reales van en registros de VFP.
        (Some(40), false) => (Arquitectura::Arm32, if marcas & 0x400 != 0 { Abi::Aapcs32 } else { Abi::Aapcs32Suave }),
        (Some(8), es64) => mips(c, &e, marcas, es64)?,
        (Some(20), false) if e.o.mayor => (Arquitectura::Ppc32, Abi::Ppc32),
        // Las dos últimas marcas dicen la versión del convenio; sin ellas, la primera se reconoce por sus descriptores.
        (Some(21), true) if marcas & 3 != 1 && !(marcas & 3 == 0 && e.secs.iter().any(|s| s.nombre == ".opd")) => (Arquitectura::Ppc64, Abi::Ppc64 { mayor: e.o.mayor }),
        (Some(21), true) => return Err("PowerPC de 64 bits con el convenio ELFv1: no admitido".into()),
        // V8 y V8+, que usa instrucciones de V9 en programas de 32 bits.
        (Some(2 | 18), false) if e.o.mayor => (Arquitectura::Sparc32, Abi::Sparc32),
        (Some(43), true) if e.o.mayor => (Arquitectura::Sparc64, Abi::Sparc64),
        (Some(4), false) if e.o.mayor => (Arquitectura::M68k, Abi::M68k),
        (m, _) => return Err(format!("ELF de arquitectura no admitida (e_machine {})", m.unwrap_or(0))),
    };
    if e.o.mayor && !c.bin.arquitectura.es_mips() && !c.bin.arquitectura.es_ppc() && !c.bin.arquitectura.es_sparc() && c.bin.arquitectura != Arquitectura::M68k {
        return Err("ELF big endian: arquitectura no admitida".into());
    }
    c.bin.mayor = e.o.mayor;
    c.bin.clase = if e.segs.iter().any(|s| s.tipo == 3) || e.o.u16(b, 16) == Some(2) { Clase::Ejecutable } else { Clase::Biblioteca };
    c.bin.base = e.segs.iter().filter(|s| s.tipo == 1).map(|s| s.dir).min().unwrap_or(0);
    c.bin.hilo = e.segs.iter().any(|s| s.tipo == 7 && s.tam > 0);
    c.bin.entrada = e.palabra(24).filter(|v| *v != 0);
    cortar_segmentos(c, &e);
    c.ordenar_regiones();
    if let Some(en) = c.bin.entrada {
        c.semilla(en, None, Origen::Entrada);
    }

    dinamico(c, &e);

    for s in &e.secs {
        if (s.nombre.starts_with(".plt") || s.nombre == ".iplt" || s.nombre == ".MIPS.stubs") && s.marcas & 4 != 0 {
            c.trampolines.push((s.dir, s.dir.saturating_add(s.tam)));
        }
        if s.nombre == ".eh_frame" && s.tipo != 8 {
            c.eh_frame.push((s.dir, s.tam));
        }
        if s.nombre == ".got.plt" || (s.nombre == ".got" && c.got.is_none()) {
            c.got = Some(s.dir);
        }
        if s.tipo == 2 {
            simbolos_estaticos(c, &e, s);
        }
    }
    elegidas(c);
    if c.eh_frame.is_empty()
        && let Some(h) = e.segs.iter().find(|s| s.tipo == 0x6474_e550)
        && let Some(dir) = eh_frame_desde_hdr(c, h.dir)
        && let Some(r) = c.bin.region(dir)
    {
        let largo = r.fin() - dir;
        c.eh_frame.push((dir, largo));
    }
    if c.bin.arquitectura == Arquitectura::Arm32 {
        exidx(c, &e);
    }
    secciones_dwarf(c, b);
    Ok(())
}

fn mips(c: &mut Carga, e: &Elf, marcas: u32, x64: bool) -> Result<(Arquitectura, Abi), String> {
    if marcas & 0x20 != 0 {
        return Err("MIPS con el convenio n32: no admitido".into());
    }
    if matches!(marcas >> 28, 9 | 10) {
        return Err("MIPS de la versión 6: no admitido".into());
    }
    if marcas & 0x0200_0000 != 0 {
        return Err("microMIPS: no admitido".into());
    }
    if marcas & 0x0400_0000 != 0 {
        c.nota("tiene código de MIPS16, que no se decodifica");
    }
    // Ni independiente de la posición ni llama a código que lo sea.
    c.gp_fijo = marcas & 6 == 0;
    // `.MIPS.abiflags`: versión, conjunto, tamaños de los registros y, en el octavo byte, qué reales usa el convenio.
    let real = e.segs.iter().find(|s| s.tipo == 0x7000_0003).and_then(|s| trozo(e.b, s.pos, s.en_archivo).get(7)).copied();
    let abi = Mips { x64, mayor: e.o.mayor, suave: real == Some(3), fr: x64 || matches!(real, Some(4 | 6 | 7)), nan2008: marcas & 0x400 != 0 };
    Ok((if x64 { Arquitectura::Mips64 } else { Arquitectura::Mips32 }, Abi::Mips(abi)))
}

/// Las funciones que se eligen al cargar (`memcpy` en un programa estático) son como las de otra biblioteca: se sabe su
/// nombre, si queda el símbolo de quien las elige, pero no cuál toca.
fn elegidas(c: &mut Carga) {
    for (ranura, a) in std::mem::take(&mut c.elegidas) {
        let nombre = c.resolutores.iter().filter(|r| r.0 == a).map(|r| &r.1).min_by_key(|n| (n.starts_with('_'), n.len(), *n)).cloned();
        c.importacion(nombre.unwrap_or_else(|| format!("elegida_{a:x}")), String::new(), Some(ranura), None);
    }
}

/// Tabla de excepciones de ARM: una entrada por función, en orden, con su dirección relativa.
fn exidx(c: &mut Carga, e: &Elf) {
    for s in e.segs.iter().filter(|s| s.tipo == 0x7000_0001) {
        for i in 0..(s.tam / 8).min(1 << 20) {
            let p = s.dir.wrapping_add(8 * i);
            let Some(w) = c.bin.u32(p).filter(|w| w >> 31 == 0) else { break };
            c.sin_modo.push(p.wrapping_add_signed(i64::from((w << 1) as i32 >> 1)) & 0xffff_fffe);
        }
    }
}

/// `.eh_frame_hdr`: solo interesa el puntero a `.eh_frame`; la tabla de búsqueda repite sus FDE.
fn eh_frame_desde_hdr(c: &Carga, dir: u64) -> Option<u64> {
    let [version, cod, ..] = c.bin.leer::<4>(dir)?;
    let v = c.bin.u32(dir + 4)? as i32;
    match (version, cod) {
        (1, 0x1b) => Some(dir.wrapping_add(4).wrapping_add(v as u64)),
        (1, 0x3b) => Some(dir.wrapping_add(v as u64)),
        (1, 0x03 | 0x0b) => Some(u64::from(v as u32)),
        _ => None,
    }
}

pub fn secciones_dwarf<'a>(c: &mut Carga<'a>, b: &'a [u8]) {
    let Ok(f) = object::File::parse(b) else { return };
    let secs: Vec<_> = f.sections().filter_map(|s| Some((seccion_dwarf(s.name().ok()?)?, s))).collect();
    let limite = (b.len() as u64).saturating_mul(20).max(64 << 20);
    let leidas: Vec<_> = secs
        .into_par_iter()
        .map(|(n, s)| {
            // El tamaño descomprimido lo declara el archivo: no se acepta uno desproporcionado.
            let d = match s.compressed_data() {
                Ok(d) if d.uncompressed_size <= limite => d.decompress().ok(),
                _ => None,
            };
            (n, d)
        })
        .collect();
    for (n, d) in leidas {
        match d {
            Some(d) => {
                c.depuracion.entry(n).or_insert(d);
            }
            None => c.nota(format!("sección {n} ilegible")),
        }
    }
}

fn simbolos_estaticos(c: &mut Carga, e: &Elf, s: &Sec) {
    let tabla = trozo(e.b, s.pos, s.tam);
    let textos = e.secs.get(s.enlace as usize).map(|t| trozo(e.b, t.pos, t.tam)).unwrap_or(&[]);
    let n = tabla.len() / if e.es64 { 24 } else { 16 };
    let lista: Vec<Sim> = (1..n).into_par_iter().filter_map(|i| e.simbolo(tabla, textos, i)).collect();
    for s in lista {
        anotar_simbolo(c, &s, false);
    }
}

fn anotar_simbolo(c: &mut Carga, s: &Sim, dinamico: bool) {
    let tipo = s.info & 15;
    // Sin sección, absolutos, de sección, de archivo y TLS no son direcciones; `$x` y `$d` son marcas de ARM.
    if s.seccion == 0 || s.seccion == 0xfff1 || matches!(tipo, 3 | 4 | 6) || s.nombre.is_empty() || s.nombre.starts_with('$') {
        return;
    }
    // En ARM, el bit 0 de una función dice que es de Thumb.
    let inicio = if c.bin.arquitectura == Arquitectura::Arm32 { s.valor & !1 } else { s.valor };
    let es_codigo = c.bin.es_codigo(s.valor);
    if tipo == 10 {
        c.resolutores.push((s.valor, s.nombre.clone()));
    }
    let es_funcion = es_codigo && (matches!(tipo, 2 | 10) || (tipo == 0 && s.info >> 4 == 1 && s.nombre == "_start"));
    if es_funcion {
        if es_trozo(&s.nombre) {
            c.fragmentos.push(Fragmento { dir: s.valor, fin: inicio.checked_add(s.tam).filter(|_| s.tam > 0), padre: None });
        } else {
            let fin = inicio.checked_add(s.tam).filter(|_| s.tam > 0);
            c.semilla(s.valor, fin, if dinamico { Origen::Exportacion } else { Origen::Simbolo });
        }
    }
    c.simbolo(s.nombre.clone(), s.valor, s.tam, es_funcion, dinamico);
}

/// Trozos fríos que GCC y LLVM separan de su función.
pub fn es_trozo(nombre: &str) -> bool {
    nombre.contains(".cold") && nombre.rsplit(".cold").next().is_some_and(|r| r.bytes().all(|b| b == b'.' || b.is_ascii_digit()))
}

fn dinamico(c: &mut Carga, e: &Elf) {
    let o = e.o;
    let Some(d) = e.segs.iter().find(|s| s.tipo == 2) else {
        return reubicaciones_sin_dinamico(c, e);
    };
    let tabla = trozo(e.b, d.pos, d.en_archivo);
    let paso = if e.es64 { 16 } else { 8 };
    let (mut v, mut bibliotecas) = ([0u64; 64], vec![]);
    // MIPS: entradas locales de la GOT, número de símbolos y primero de los que tienen entrada propia.
    let (mut locales, mut simbolos, mut primero) = (0, 0, 0);
    let mips = c.bin.arquitectura.es_mips();
    let sparc = c.bin.arquitectura.es_sparc();
    let (mut relr, mut relrsz, mut gnu_hash, mut versym, mut verneed, mut verneednum) = (0, 0, 0, 0, 0, 0);
    for t in tabla.chunks_exact(paso) {
        let (k, x) = if e.es64 {
            (o.u64(t, 0).unwrap_or(0), o.u64(t, 8).unwrap_or(0))
        } else {
            (o.u32(t, 0).unwrap_or(0).into(), o.u32(t, 4).unwrap_or(0).into())
        };
        match k {
            0 => break,
            1 => bibliotecas.push(x),
            35 => relrsz = x,
            36 => relr = x,
            2..64 => v[k as usize] = x,
            0x6fff_fef5 => gnu_hash = x,
            0x6fff_fff0 => versym = x,
            0x6fff_fffe => verneed = x,
            0x6fff_ffff => verneednum = x,
            0x7000_000a => locales = x,
            0x7000_0011 => simbolos = x,
            0x7000_0013 => primero = x,
            _ => {}
        }
    }
    let [pltrelsz, pltgot, hash, strtab, symtab, rela, relasz] = [v[2], v[3], v[4], v[5], v[6], v[7], v[8]];
    let (strsz, init, fini, rel, relsz, pltrel, jmprel) = (v[10], v[12], v[13], v[17], v[18], v[20], v[23]);
    let puntero = c.bin.arquitectura.bytes_puntero() as u64;
    c.punteros_precisos = c.bin.clase == Clase::Biblioteca || o.u16(e.b, 16) == Some(3);
    if pltgot != 0 {
        c.got = Some(pltgot);
    }
    let textos = trozo(e.en(strtab), 0, strsz);
    let bibliotecas: Vec<String> = bibliotecas.iter().filter_map(|p| cadena(textos, *p as usize)).collect();

    let mut relocs = vec![];
    let mut leer = |dir: u64, tam: u64, con_sumando: bool| {
        let t = trozo(e.en(dir), 0, tam);
        let n = if e.es64 { if con_sumando { 24 } else { 16 } } else if con_sumando { 12 } else { 8 };
        relocs.par_extend(t.par_chunks_exact(n).filter_map(|r| {
            Some(if e.es64 {
                let i = o.u64(r, 8)?;
                // En MIPS de 64 bits son tres tipos de un byte después del símbolo, en el orden del archivo.
                let (tipo, s) = if mips { (r[15].into(), o.u32(r, 8)? as usize) } else if sparc { ((i & 0xff) as u32, (i >> 32) as usize) } else { ((i & 0xffff_ffff) as u32, (i >> 32) as usize) };
                (o.u64(r, 0)?, tipo, s, o.u64(r, 16))
            } else {
                let i = o.u32(r, 4)?;
                (o.u32(r, 0)?.into(), i & 0xff, (i >> 8) as usize, o.u32(r, 8).map(u64::from))
            })
        }));
    };
    leer(rela, relasz, true);
    leer(rel, relsz, false);
    leer(jmprel, pltrelsz, pltrel == 7);

    // Ninguna entrada da el número de símbolos: se toma el mayor que citan las tablas hash y las reubicaciones.
    let tabla = e.en(symtab);
    let tam_sim = if e.es64 { 24 } else { 16 };
    let mut n = o.u32(e.en(hash), 4).filter(|_| hash != 0).unwrap_or(0) as usize;
    if gnu_hash != 0 {
        n = n.max(contar_gnu_hash(e, gnu_hash).unwrap_or(0));
    }
    if mips {
        n = n.max(simbolos.min(1 << 32) as usize);
    }
    n = n.max(relocs.iter().map(|r| r.2 + 1).max().unwrap_or(0)).min(tabla.len() / tam_sim);
    let versiones = leer_versiones(e, verneed, verneednum, textos);
    let vs = e.en(versym);
    let sims: Vec<Sim> = (0..n)
        .into_par_iter()
        .map(|i| {
            let mut s = e.simbolo(tabla, textos, i).unwrap_or(Sim { nombre: String::new(), info: 0, seccion: 0, valor: 0, tam: 0, version: None });
            s.version = o.u16(vs, i * 2).filter(|_| versym != 0).map(|v| v & 0x7fff);
            s
        })
        .collect();
    for s in &sims {
        anotar_simbolo(c, s, true);
    }
    let unica = if bibliotecas.len() == 1 { bibliotecas[0].clone() } else { String::new() };
    let biblioteca = |s: &Sim| s.version.and_then(|v| versiones.iter().find(|x| x.0 == v)).map_or_else(|| unica.clone(), |x| x.1.clone());

    let mut con_ranura = vec![false; sims.len()];
    let maquina = c.bin.arquitectura;
    for (dir, tipo, i, sumando) in relocs {
        let a = sumando.unwrap_or_else(|| c.bin.puntero(dir).unwrap_or(0));
        aplicar(c, maquina, dir, tipo, sims.get(i).filter(|_| i != 0), a, &biblioteca);
        if let (Some(x), true) = (con_ranura.get_mut(i), i != 0) {
            *x = true;
        }
    }
    aplicar_relr(c, e, relr, relrsz);
    if mips && pltgot != 0 {
        // La GOT no lleva reubicaciones: primero las entradas locales, que ya traen su valor, y después una por símbolo.
        let en = |i: u64| pltgot.wrapping_add(i.wrapping_mul(puntero));
        for i in 2..locales.min(1 << 20) {
            c.punteros.extend(c.bin.puntero(en(i)));
        }
        for (k, i) in (primero as usize..sims.len()).enumerate() {
            let (s, dir) = (&sims[i], en(locales.wrapping_add(k as u64)));
            con_ranura[i] = true;
            if s.seccion != 0 {
                c.escribir_puntero(dir, s.valor);
                c.punteros.push(s.valor);
            } else if !s.nombre.is_empty() {
                c.escribir_puntero(dir, 0);
                let b = biblioteca(s);
                // Un símbolo sin definir con valor es su trampolín.
                let trampolin = Some(s.valor).filter(|v| *v != 0 && c.bin.es_codigo(*v));
                if let Some(d) = trampolin {
                    c.trampolines.push((d, d + 16));
                }
                c.importacion(s.nombre.clone(), b, Some(dir), trampolin);
            }
        }
    }
    for (s, usado) in sims.iter().zip(con_ranura) {
        if s.seccion == 0 && !usado && !s.nombre.is_empty() {
            let b = biblioteca(s);
            c.importacion(s.nombre.clone(), b, None, None);
        }
    }

    for f in [init, fini] {
        if f != 0 {
            c.semilla(f, None, Origen::Inicializador);
        }
    }
    for (dir, tam) in [(v[25], v[27]), (v[26], v[28]), (v[32], v[33])] {
        for i in 0..(tam / puntero).min(1 << 20) {
            let Some(f) = c.bin.puntero(dir.wrapping_add(i * puntero)) else { break };
            if f != 0 && f != u64::MAX {
                c.semilla(f, None, Origen::Inicializador);
            }
        }
    }
}

/// Ejecutable estático: solo tiene, si acaso, reubicaciones IRELATIVE en una sección suelta.
fn reubicaciones_sin_dinamico(c: &mut Carga, e: &Elf) {
    let o = e.o;
    let maquina = c.bin.arquitectura;
    for s in e.secs.iter().filter(|s| matches!(s.tipo, 4 | 9) && s.marcas & 2 != 0) {
        let n = match (e.es64, s.tipo == 4) {
            (true, true) => 24,
            (true, false) => 16,
            (false, true) => 12,
            (false, false) => 8,
        };
        for r in trozo(e.b, s.pos, s.tam).chunks_exact(n) {
            let (dir, tipo, a) = if e.es64 {
                (o.u64(r, 0).unwrap_or(0), o.u64(r, 8).unwrap_or(0) as u32, o.u64(r, 16))
            } else {
                (o.u32(r, 0).unwrap_or(0).into(), o.u32(r, 4).unwrap_or(0) & 0xff, o.u32(r, 8).map(u64::from))
            };
            let a = a.unwrap_or_else(|| c.bin.puntero(dir).unwrap_or(0));
            aplicar(c, maquina, dir, tipo, None, a, &|_| String::new());
        }
    }
    let puntero = c.bin.arquitectura.bytes_puntero() as u64;
    for s in e.secs.iter().filter(|s| matches!(s.tipo, 14..=16) && s.marcas & 2 != 0) {
        for i in 0..(s.tam / puntero).min(1 << 20) {
            match c.bin.puntero(s.dir.wrapping_add(i * puntero)) {
                Some(f) if f != 0 && f != u64::MAX => c.semilla(f, None, Origen::Inicializador),
                Some(_) => {}
                None => break,
            }
        }
    }
    for s in e.secs.iter().filter(|s| matches!(s.nombre.as_str(), ".init" | ".fini") && s.marcas & 4 != 0) {
        c.semilla(s.dir, None, Origen::Inicializador);
    }
}

fn aplicar(c: &mut Carga, m: Arquitectura, dir: u64, tipo: u32, s: Option<&Sim>, a: u64, biblioteca: &dyn Fn(&Sim) -> String) {
    use Arquitectura::*;
    enum Que {
        Relativa,
        Simbolo { con_sumando: bool, ranura: bool },
        Copia,
        Resolutor,
        Tls,
        Otra,
    }
    use Que::*;
    if m.es_sparc() && tipo == 21 {
        return plt_sparc(c, dir, s, biblioteca);
    }
    let que = match (m, tipo) {
        (_, 0) => return,
        (Sparc32 | Sparc64 | M68k, 22) => Relativa,
        (Sparc32, 3 | 23) | (Sparc64, 32 | 54) | (M68k, 1) => Simbolo { con_sumando: true, ranura: false },
        (Sparc32 | Sparc64, 20) | (M68k, 20 | 21) => Simbolo { con_sumando: false, ranura: true },
        (Sparc32 | Sparc64 | M68k, 19) => Copia,
        (Sparc32 | Sparc64, 249) => Resolutor,
        (Sparc32 | Sparc64, 74..=79) | (M68k, 40..=42) => Tls,
        (X86_64 | X86, 8) | (Arm64, 1027) | (Riscv64 | Riscv32, 3) | (Arm32, 23) | (Ppc32 | Ppc64, 22) => Relativa,
        (Mips32 | Mips64, 3) => if s.is_some() { Simbolo { con_sumando: true, ranura: false } } else { Relativa },
        (Mips32 | Mips64, 51 | 127) => Simbolo { con_sumando: false, ranura: true },
        (Mips32 | Mips64, 126) => Copia,
        (Mips32 | Mips64, 128) => Resolutor,
        (Mips32 | Mips64, 38..=50) => Tls,
        (X86_64, 1) | (Ppc32, 1) | (Ppc64, 38) => Simbolo { con_sumando: true, ranura: false },
        (Ppc32 | Ppc64, 20 | 21) => Simbolo { con_sumando: false, ranura: true },
        (Ppc32 | Ppc64, 19) => Copia,
        (Ppc32 | Ppc64, 248) => Resolutor,
        (Ppc32 | Ppc64, 67..=94) => Tls,
        (X86, 1) | (Arm32, 2) => Simbolo { con_sumando: true, ranura: false },
        (Arm64, 257) => Simbolo { con_sumando: true, ranura: false },
        (Riscv64, 2) | (Riscv32, 1) => Simbolo { con_sumando: true, ranura: false },
        (Riscv64 | Riscv32, 5) => Simbolo { con_sumando: true, ranura: true },
        (X86_64 | X86, 6 | 7) => Simbolo { con_sumando: false, ranura: true },
        (Arm64, 1025 | 1026) | (Arm32, 21 | 22) => Simbolo { con_sumando: false, ranura: true },
        (X86_64 | X86, 5) | (Arm64, 1024) | (Riscv64 | Riscv32, 4) | (Arm32, 20) => Copia,
        (X86_64, 37) | (X86, 42) | (Arm64, 1032) | (Riscv64 | Riscv32, 58) | (Arm32, 160) => Resolutor,
        (X86_64, 16..=18 | 36) | (X86, 14 | 35..=37 | 41) | (Arm64, 1028..=1031) | (Riscv64 | Riscv32, 6..=12) | (Arm32, 13 | 17..=19) => Tls,
        _ => Otra,
    };
    match que {
        Relativa => {
            if !c.escribir_puntero(dir, a) {
                c.nota("reubicaciones relativas fuera de la imagen");
            }
            c.punteros.push(a);
        }
        Resolutor => {
            c.escribir_puntero(dir, 0);
            c.elegidas.push((dir, a));
            c.semilla(a, None, Origen::Inicializador);
        }
        Simbolo { con_sumando, ranura } => {
            let Some(s) = s else { return };
            let a = if con_sumando { a } else { 0 };
            if s.seccion != 0 {
                if s.info & 15 == 10 {
                    // Lo que llega a la ranura es la función que elija, no ella.
                    c.escribir_puntero(dir, 0);
                    c.elegidas.push((dir, s.valor));
                    return c.semilla(s.valor, None, Origen::Inicializador);
                }
                let v = s.valor.wrapping_add(a);
                c.escribir_puntero(dir, v);
                c.punteros.push(v);
                if ranura { c.enlazadas.insert(dir, v); }
            } else {
                c.escribir_puntero(dir, 0);
                let b = biblioteca(s);
                c.importacion(s.nombre.clone(), b, Some(dir), None);
            }
        }
        Copia => {
            if let Some(s) = s {
                c.simbolo(s.nombre.clone(), dir, s.tam, false, false);
            }
        }
        Tls => {}
        Otra => c.nota(format!("reubicación dinámica de tipo {tipo} sin aplicar")),
    }
}

/// En SPARC no hay ranura: el cargador escribe el salto en la propia entrada de la PLT.
fn plt_sparc(c: &mut Carga, dir: u64, s: Option<&Sim>, biblioteca: &dyn Fn(&Sim) -> String) {
    let Some(s) = s else { return };
    if s.seccion == 0 {
        let b = biblioteca(s);
        return c.importacion(s.nombre.clone(), b, None, Some(dir));
    }
    // sethi %hi(v), %g1; jmp %g1+%lo(v); nop
    if let Ok(v) = u32::try_from(s.valor) {
        for (k, w) in [0x0300_0000 | v >> 10, 0x81c0_6000 | v & 0x3ff, 0x0100_0000].into_iter().enumerate() {
            c.escribir(dir.wrapping_add(4 * k as u64), &w.to_be_bytes());
        }
        if s.info & 15 != 10 {
            c.bin.enlaces.push((dir, s.valor));
        }
    }
}

/// DT_RELR: direcciones pares y mapas de bits de palabras que ya contienen su valor.
fn aplicar_relr(c: &mut Carga, e: &Elf, dir: u64, tam: u64) {
    if dir == 0 {
        return;
    }
    let n = if e.es64 { 8 } else { 4 };
    let mut p = 0u64;
    for w in trozo(e.en(dir), 0, tam).chunks_exact(n) {
        let w = if e.es64 { e.o.u64(w, 0) } else { e.o.u32(w, 0).map(u64::from) }.unwrap_or(0);
        if w & 1 == 0 {
            c.punteros.extend(c.bin.puntero(w));
            p = w.wrapping_add(n as u64);
        } else {
            for i in 0..(n as u64 * 8 - 1) {
                if w >> (i + 1) & 1 != 0 {
                    c.punteros.extend(c.bin.puntero(p.wrapping_add(i * n as u64)));
                }
            }
            p = p.wrapping_add((n as u64 * 8 - 1) * n as u64);
        }
    }
}

fn contar_gnu_hash(e: &Elf, dir: u64) -> Option<usize> {
    let t = e.en(dir);
    let (cubos, inicio, filtro) = (e.o.u32(t, 0)? as usize, e.o.u32(t, 4)? as usize, e.o.u32(t, 8)? as usize);
    let p = 16 + filtro.checked_mul(if e.es64 { 8 } else { 4 })?;
    let mayor = trozo(t, p as u64, cubos as u64 * 4).as_chunks::<4>().0.iter().filter_map(|x| e.o.u32(x, 0)).max()? as usize;
    if mayor < inicio {
        return Some(inicio);
    }
    let cadenas = p.checked_add(cubos.checked_mul(4)?)?;
    let mut i = mayor;
    while e.o.u32(t, cadenas.checked_add((i - inicio).checked_mul(4)?)?)? & 1 == 0 {
        i += 1;
    }
    Some(i + 1)
}

/// Biblioteca que aporta cada versión de símbolo requerida.
fn leer_versiones(e: &Elf, dir: u64, n: u64, textos: &[u8]) -> Vec<(u16, String)> {
    let (t, mut v, mut p) = (e.en(dir), vec![], 0usize);
    for _ in 0..n.min(4096) {
        let Some((cuantas, archivo, aux, sig)) = (|| Some((e.o.u16(t, p + 2)?, e.o.u32(t, p + 4)?, e.o.u32(t, p + 8)?, e.o.u32(t, p + 12)?)))() else { break };
        let nombre = cadena(textos, archivo as usize).unwrap_or_default();
        let mut q = p.saturating_add(aux as usize);
        for _ in 0..cuantas {
            let Some((id, paso)) = (|| Some((e.o.u16(t, q.checked_add(6)?)?, e.o.u32(t, q.checked_add(12)?)?)))() else { break };
            v.push((id & 0x7fff, nombre.clone()));
            if paso == 0 || v.len() > 1 << 16 {
                break;
            }
            q = q.saturating_add(paso as usize);
        }
        if sig == 0 {
            break;
        }
        p = p.saturating_add(sig as usize);
    }
    v
}
