//! PE de Windows (32 y 64 bits, x86 y ARM64).

use crate::carga::Carga;
use crate::elf::{es_trozo, secciones_dwarf};
use crate::lectura::{cadena, trozo, u16, u32};
use crate::modelo::*;
use object::read::coff::CoffHeader;
use object::read::pe::{ImageNtHeaders, ImageOptionalHeader, ImageThunkData, PeFile};
use object::{LittleEndian as LE, Object, ObjectSymbol, SymbolKind};

pub fn cargar<'a>(c: &mut Carga<'a>, b: &'a [u8]) -> Result<(), String> {
    let nt = u32(b, 0x3c).ok_or("cabecera PE truncada")? as usize;
    match u16(b, nt.saturating_add(24)) {
        Some(0x20b) => cargar_pe::<object::pe::ImageNtHeaders64>(c, b),
        Some(0x10b) => cargar_pe::<object::pe::ImageNtHeaders32>(c, b),
        _ => Err("cabecera PE sin arquitectura reconocible".into()),
    }
}

fn cargar_pe<'a, Pe: ImageNtHeaders>(c: &mut Carga<'a>, b: &'a [u8]) -> Result<(), String> {
    let f = PeFile::<Pe>::parse(b).map_err(|e| format!("PE ilegible: {e}"))?;
    let (cab, opt) = (f.nt_headers().file_header(), f.nt_headers().optional_header());
    c.bin.formato = Formato::Pe;
    (c.bin.arquitectura, c.bin.abi) = match cab.machine.get(LE).0 {
        0x8664 => (Arquitectura::X86_64, Abi::Win64),
        0x14c => (Arquitectura::X86, Abi::Win32),
        0xaa64 => (Arquitectura::Arm64, Abi::WinArm64),
        m => return Err(format!("PE de arquitectura no admitida ({m:#x})")),
    };
    let marcas: u16 = cab.characteristics.get(LE).0;
    c.bin.clase = if marcas & 0x2000 != 0 { Clase::Biblioteca } else { Clase::Ejecutable };
    let base = opt.image_base();
    c.bin.base = base;
    let va = |rva: u32| base.wrapping_add(u64::from(rva));

    let cabeceras = u64::from(opt.size_of_headers()).min(b.len() as u64);
    c.region("cabeceras", base, trozo(b, 0, cabeceras), cabeceras, (true, false, false));
    let bajo = opt.section_alignment() < 0x1000;
    // Los nombres largos (`/4`) están en la tabla de cadenas COFF.
    let textos = cab.symbols(b).map(|t| t.strings()).unwrap_or_default();
    for s in f.section_table().iter() {
        let nombre = s.name(textos).ok().map(|n| String::from_utf8_lossy(n).into_owned());
        let nombre = nombre.unwrap_or_else(|| String::from_utf8_lossy(s.raw_name()).into_owned());
        let (tv, tr) = (u64::from(s.virtual_size.get(LE)), u64::from(s.size_of_raw_data.get(LE)));
        let mut pos = u64::from(s.pointer_to_raw_data.get(LE));
        if !bajo {
            pos &= !0x1ff; // El cargador de Windows redondea hacia abajo.
        }
        let m: u32 = s.characteristics.get(LE).0;
        let tam = if tv == 0 { tr } else { tv };
        let datos = if pos == 0 { &[][..] } else { trozo(b, pos, tr.min(tam)) };
        c.region(nombre, va(s.virtual_address.get(LE)), datos, tam, (m & 0x4000_0000 != 0, m & 0x8000_0000 != 0, m & 0x2000_0000 != 0));
    }
    c.ordenar_regiones();
    let entrada = opt.address_of_entry_point();
    if entrada != 0 {
        c.bin.entrada = Some(va(entrada));
        c.semilla(va(entrada), None, Origen::Entrada);
    }

    if let Err(e) = importaciones::<Pe>(c, &f, base) {
        c.nota(format!("tabla de importaciones dañada: {e}"));
    }
    if let Err(e) = exportaciones(c, &f, base) {
        c.nota(format!("tabla de exportaciones dañada: {e}"));
    }
    reubicaciones(c, &f, base);
    let dir = |c: &Carga, i: usize| {
        let d = f.data_directory(i)?;
        let (a, n) = (d.virtual_address.get(LE), d.size.get(LE));
        (a != 0 && c.bin.region(va(a)).is_some()).then_some((va(a), u64::from(n)))
    };
    if let Some((d, n)) = dir(c, 3) {
        crate::excepciones::pdata(c, d, n);
    }
    let p = c.bin.arquitectura.bytes_puntero() as u64;
    if let Some((d, _)) = dir(c, 9) {
        // Retrollamadas TLS: tabla de punteros terminada en cero.
        if let Some(t) = c.bin.puntero(d + 3 * p) {
            for i in 0..1024 {
                match c.bin.puntero(t.wrapping_add(i * p)) {
                    Some(v) if v != 0 => c.semilla(v, None, Origen::Inicializador),
                    _ => break,
                }
            }
        }
    }
    if let Some((d, _)) = dir(c, 10) {
        configuracion(c, d, base);
    }

    // Tabla de símbolos COFF: la dejan MinGW y Go.
    for s in f.symbols() {
        let Ok(nombre) = s.name() else { continue };
        if nombre.is_empty() || matches!(s.kind(), SymbolKind::Section | SymbolKind::File) || s.section_index().is_none() {
            continue;
        }
        let d = s.address();
        if c.bin.region(d).is_none() || (nombre.starts_with('.') && !nombre.contains("text.")) {
            continue;
        }
        let es_fun = c.bin.es_codigo(d) && s.kind() == SymbolKind::Text;
        if es_fun && es_trozo(nombre) {
            c.fragmentos.push(Fragmento { dir: d, fin: None, padre: None });
        } else if es_fun {
            c.semilla(d, None, Origen::Simbolo);
        }
        c.simbolo(nombre.to_string(), d, s.size(), es_fun, false);
    }
    if let Ok(secs) = object::File::parse(b) {
        for s in object::Object::sections(&secs) {
            if object::ObjectSection::name(&s) == Ok(".eh_frame") {
                c.eh_frame.push((object::ObjectSection::address(&s), object::ObjectSection::size(&s)));
            }
        }
    }
    if c.eh_frame.is_empty() {
        let e: Vec<_> = c.bin.regiones.iter().filter(|r| r.nombre.starts_with(".eh_fram")).map(|r| (r.dir, r.tam)).collect();
        c.eh_frame = e;
    }
    secciones_dwarf(c, b);
    if let Some((d, n)) = dir(c, 6) {
        for i in 0..(n / 28).min(64) {
            let e = d + i * 28;
            if c.bin.u32(e + 12) == Some(2) && c.bin.u32(e + 20).and_then(|r| c.bin.u32(va(r))) == Some(0x5344_5352) {
                let r = va(c.bin.u32(e + 20).unwrap_or(0));
                if let (Some(guid), Some(edad), Some(ruta)) = (c.bin.leer(r + 4), c.bin.u32(r + 20), c.bin.desde(r + 24).and_then(|t| cadena(t, 0))) {
                    c.bin.pdb = Some(ReferenciaPdb { ruta, guid, edad });
                }
            }
        }
    }
    Ok(())
}

fn importaciones<Pe: ImageNtHeaders>(c: &mut Carga, f: &PeFile<Pe>, base: u64) -> Result<(), Box<dyn std::error::Error>> {
    let paso = c.bin.arquitectura.bytes_puntero() as u64;
    let texto = |b: &[u8]| String::from_utf8_lossy(&b[..b.len().min(4096)]).into_owned();
    let mut lista = vec![];
    // Un archivo hostil puede citar mil veces la misma tabla: el total no puede superar lo que cabe en él.
    let mut quedan = f.data().len() / 2 + 1024;
    if let Some(t) = f.import_table()? {
        let mut d = t.descriptors()?;
        while let Some(d) = d.next()? {
            let bib = texto(t.name(d.name.get(LE)).unwrap_or(b"?"));
            let iat = d.first_thunk.get(LE);
            let nombres = match d.original_first_thunk.get(LE) {
                0 => iat,
                n => n,
            };
            let Ok(mut l) = t.thunks(nombres) else { continue };
            let mut i = 0;
            while let Ok(Some(x)) = l.next::<Pe>() {
                quedan = quedan.saturating_sub(1);
                if quedan == 0 {
                    return Err("más entradas de las que caben en el archivo".into());
                }
                let n = nombre::<Pe>(x, |r| t.hint_name(r).ok().map(|n| texto(n.1)));
                lista.push((n, bib.clone(), base.wrapping_add(u64::from(iat)).wrapping_add(i * paso)));
                i += 1;
            }
        }
    }
    if let Some(t) = f.delay_load_import_table()? {
        let mut d = t.descriptors()?;
        while let Some(d) = d.next()? {
            let bib = texto(t.name(d.dll_name_rva.get(LE)).unwrap_or(b"?"));
            let iat = d.import_address_table_rva.get(LE);
            let Ok(mut l) = t.thunks(d.import_name_table_rva.get(LE)) else { continue };
            let mut i = 0;
            while let Ok(Some(x)) = l.next::<Pe>() {
                quedan = quedan.saturating_sub(1);
                if quedan == 0 {
                    return Err("más entradas de las que caben en el archivo".into());
                }
                let n = nombre::<Pe>(x, |r| t.hint_name(r).ok().map(|n| texto(n.1)));
                let ranura = base.wrapping_add(u64::from(iat)).wrapping_add(i * paso);
                // La ranura apunta al principio a la rutina que carga la biblioteca: es código que nadie más cita.
                c.punteros.extend(c.bin.puntero(ranura));
                lista.push((n, bib.clone(), ranura));
                i += 1;
            }
        }
    }
    for (n, b, r) in lista {
        c.escribir_puntero(r, 0);
        c.importacion(n, b, Some(r), None);
    }
    Ok(())
}

fn nombre<Pe: ImageNtHeaders>(t: Pe::ImageThunkData, por_nombre: impl Fn(u32) -> Option<String>) -> String {
    if t.is_ordinal() {
        format!("Ordinal_{}", t.ordinal())
    } else {
        por_nombre(t.address()).unwrap_or_else(|| "?".into())
    }
}

fn exportaciones<Pe: ImageNtHeaders>(c: &mut Carga, f: &PeFile<Pe>, base: u64) -> Result<(), Box<dyn std::error::Error>> {
    let Some(t) = f.export_table()? else { return Ok(()) };
    let mut con_nombre = rustc_hash::FxHashSet::default();
    for (p, i) in t.name_iter() {
        let (Ok(n), Ok(rva)) = (t.name_from_pointer(p), t.address_by_index(i)) else { continue };
        if t.is_forward(rva) {
            continue;
        }
        con_nombre.insert(rva);
        let d = base.wrapping_add(rva.into());
        let es = c.bin.es_codigo(d);
        if es {
            c.semilla(d, None, Origen::Exportacion);
        }
        c.simbolo(String::from_utf8_lossy(&n[..n.len().min(4096)]).into_owned(), d, 0, es, true);
    }
    let ord = u32::from(t.ordinal_base());
    for (i, a) in t.addresses().iter().enumerate() {
        let rva = a.get(LE);
        let d = base.wrapping_add(rva.into());
        if rva != 0 && !t.is_forward(rva) && !con_nombre.contains(&rva) && c.bin.es_codigo(d) {
            c.semilla(d, None, Origen::Exportacion);
            c.simbolo(format!("Ordinal_{}", ord + i as u32), d, 0, true, true);
        }
    }
    Ok(())
}

/// La imagen queda en su base preferida, así que no hay nada que sumar: las reubicaciones dicen dónde hay punteros.
fn reubicaciones<Pe: ImageNtHeaders>(c: &mut Carga, f: &PeFile<Pe>, base: u64) {
    let Ok(Some(mut bloques)) = f.data_directories().relocation_blocks(f.data(), &f.section_table()) else { return };
    let mut lugares = vec![];
    loop {
        match bloques.next() {
            Ok(Some(b)) => lugares.extend(b.filter(|r| matches!(r.typ.0, 3 | 10)).map(|r| base.wrapping_add(r.virtual_address.into()))),
            Ok(None) => break,
            Err(_) => return c.nota("tabla de reubicaciones dañada"),
        }
    }
    // Los que están en código son operandos absolutos, que ya ve el desensamblado.
    let v: Vec<u64> = lugares.iter().filter(|l| !c.bin.es_codigo(**l)).filter_map(|l| c.bin.puntero(*l)).collect();
    c.punteros_precisos = !lugares.is_empty();
    c.punteros.extend(v);
}

/// Configuración de carga: tablas de SafeSEH y de Control Flow Guard, que enumeran inicios de función.
fn configuracion(c: &mut Carga, d: u64, base: u64) {
    let largo = c.bin.u32(d).unwrap_or(0);
    let p = c.bin.arquitectura.bytes_puntero() as u64;
    let (seh, cfg) = if p == 4 { (0x40, 0x50) } else { (0x60, 0x80) };
    if p == 4 && largo >= 0x48 {
        tabla_rva(c, d + seh, 4, base, Origen::Excepciones);
    }
    if u64::from(largo) >= cfg + 2 * p + 4 {
        let marcas = c.bin.u32(d + cfg + 2 * p).unwrap_or(0);
        if marcas & 0x400 != 0 {
            tabla_rva(c, d + cfg, 4 + u64::from(marcas >> 28), base, Origen::PunteroEnDatos);
        }
    }
}

fn tabla_rva(c: &mut Carga, d: u64, paso: u64, base: u64, o: Origen) {
    let p = c.bin.arquitectura.bytes_puntero() as u64;
    let (Some(t), Some(n)) = (c.bin.puntero(d), c.bin.puntero(d + p)) else { return };
    for i in 0..n.min(1 << 22) {
        let Some(rva) = c.bin.u32(t.wrapping_add(i * paso)) else { break };
        let f = base.wrapping_add(rva.into());
        if o == Origen::PunteroEnDatos { c.punteros.push(f) } else { c.semilla(f, None, o) }
    }
}
