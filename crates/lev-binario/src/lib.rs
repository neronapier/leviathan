//! Carga ejecutables ELF, PE y Mach-O y encuentra sus funciones sin herramientas externas.
//!
//! [`cargar`] construye la imagen en memoria con las reubicaciones aplicadas, asocia cada importación a su ranura y a su
//! trampolín y localiza los inicios de función, indicando de dónde sale cada uno y si es seguro o solo probable.
#![forbid(unsafe_code)]

mod analisis;
mod arm32;
mod cadenas;
mod carga;
pub mod depuracion;
mod dwarf;
mod elf;
mod excepciones;
mod funciones;
mod go;
pub mod go_meta;
mod lectura;
mod macho;
mod mips;
mod ppc;
mod modelo;
pub mod nombres;
mod objeto;
mod pdb;
mod pe;
pub mod prototipos;
mod riscv;
mod m68k;
mod sparc;
mod swift;
mod valores;

pub use analisis::{desensamblar_arm64, TextoArm64};
pub use arm32::texto as desensamblar_arm32;
pub use mips::texto as desensamblar_mips;
pub use ppc::texto as desensamblar_ppc;
pub use modelo::*;
pub use riscv::texto as desensamblar_riscv;
pub use m68k::texto as desensamblar_m68k;
pub use sparc::texto as desensamblar_sparc;
pub use valores::Texto;

use carga::Carga;
use rustc_hash::FxHashMap;

/// Carga un ejecutable, biblioteca u objeto.
pub fn cargar(bytes: &[u8]) -> Result<Binario, String> {
    cargar_con_pdb(bytes, None)
}

/// Igual que [`cargar`], con el contenido del PDB que acompaña a un PE (su ruta original está en `Binario::pdb`).
pub fn cargar_con_pdb(bytes: &[u8], pdb: Option<&[u8]>) -> Result<Binario, String> {
    let mut c = Carga::nueva(bytes.len());
    let bytes = macho::elegir(&mut c, bytes)?.unwrap_or(bytes);
    match bytes {
        [0x7f, b'E', b'L', b'F', ..] if elf::es_relocalizable(bytes) => objeto::cargar(&mut c, bytes)?,
        [0x7f, b'E', b'L', b'F', ..] => elf::cargar(&mut c, bytes)?,
        [0xcf | 0xce, 0xfa, 0xed, 0xfe, ..] if macho::es_objeto(bytes) => objeto::cargar(&mut c, bytes)?,
        [0xcf | 0xce, 0xfa, 0xed, 0xfe, ..] => macho::cargar(&mut c, bytes)?,
        [b'M', b'Z', ..] => pe::cargar(&mut c, bytes)?,
        // COFF suelto: no tiene firma, solo el código de la máquina; la forma ampliada empieza por 0000 FFFF.
        [0x64, 0x86, ..] | [0x4c, 0x01, ..] | [0x64, 0xaa, ..] | [0, 0, 0xff, 0xff, ..] => objeto::cargar(&mut c, bytes)?,
        _ => return Err("formato no reconocido: se esperaba ELF, PE, COFF o Mach-O".into()),
    }
    completar(&mut c, pdb);
    Ok(c.bin)
}

fn completar(c: &mut Carga, pdb: Option<&[u8]>) {
    if c.bin.formato == Formato::Coff {
        let zonas: Vec<_> = c.bin.regiones.iter().filter(|r| r.nombre.starts_with(".pdata")).map(|r| (r.dir, r.tam)).collect();
        for (d, n) in zonas {
            excepciones::pdata(c, d, n);
        }
    }
    excepciones::eh_frame(c);
    let de_go = go::pclntab(c);
    for f in &de_go {
        c.semilla(f.dir, Some(f.fin), Origen::Pclntab);
    }

    let secciones = std::mem::take(&mut c.depuracion);
    let mayor = c.bin.mayor;
    let (dwarf, pdb) = rayon::join(
        || dwarf::leer(&secciones, mayor),
        || pdb.map(|p| pdb::leer(p, c.bin.base, c.bin.arquitectura.bytes_puntero() as u8)),
    );
    let mut dep = dwarf;
    match pdb {
        Some(Ok(p)) => {
            if c.bin.pdb.as_ref().is_some_and(|r| r.guid != p.guid && r.guid != volteado(p.guid)) {
                c.nota("el PDB no corresponde a este ejecutable (GUID distinto): no se usa");
            } else {
                for (n, d, f) in p.publicos {
                    let f = f && c.bin.es_codigo(d);
                    if f {
                        c.semilla(d, None, Origen::Depuracion);
                    }
                    c.simbolo(n, d, 0, f, false);
                }
                dep = Some(p.dep);
            }
        }
        Some(Err(e)) => c.nota(e),
        None => {}
    }
    if let Some(d) = &mut dep {
        for n in std::mem::take(&mut d.notas) {
            c.nota(n);
        }
        // Las unidades de código descartado conservan direcciones que ya no existen.
        d.funciones.retain(|f| c.bin.es_codigo(f.dir));
        for f in &d.funciones {
            c.semilla(f.dir, Some(f.fin), Origen::Depuracion);
            for t in &f.trozos {
                c.fragmentos.push(Fragmento { dir: t.0, fin: Some(t.1), padre: Some(f.dir) });
            }
        }
    }
    c.bin.depuracion = dep;

    // Go y LC_FUNCTION_STARTS enumeran todo: deducir más solo añadiría errores.
    let con_c = c.bin.importaciones.iter().any(|i| i.original.contains("libc_start_main"));
    let exhaustivo = (!de_go.is_empty() && !con_c) || c.semillas.iter().any(|s| s.origen == Origen::FunctionStarts);
    if matches!(c.bin.arquitectura, Arquitectura::Riscv64 | Arquitectura::Riscv32) {
        c.bin.gp = riscv::gp(&c.bin);
    }
    if c.bin.arquitectura.es_mips() && (c.got.is_none() || c.gp_fijo) {
        // Programa de direcciones fijas: `gp` apunta a los datos pequeños y no cambia. Con GOT, su sitio es el de siempre.
        c.bin.gp = c.bin.simbolos.iter().find(|s| s.original == "_gp").map(|s| s.dir).or(c.got.map(|g| g.wrapping_add(0x7ff0)));
    }
    if c.bin.arquitectura == Arquitectura::Ppc64 {
        c.bin.gp = ppc::toc(&c.bin);
    }
    if c.bin.arquitectura == Arquitectura::Ppc32 {
        c.bin.gp = ppc::base_plt(&c.bin);
    }
    funciones::buscar(c, exhaustivo);

    let s = &mut c.bin.simbolos;
    s.sort_by(|a, b| (a.dir, &a.original, b.tam).cmp(&(b.dir, &b.original, a.tam)));
    s.dedup_by(|a, b| a.dir == b.dir && a.original == b.original);
    nombres::traducir(&mut c.bin);
    c.bin.cadenas = cadenas::buscar(&c.bin);
    nombrar(c, de_go);
}

/// Los tres primeros campos de un GUID se guardan en orden inverso según quién lo escriba.
fn volteado(mut g: [u8; 16]) -> [u8; 16] {
    g[..4].reverse();
    g[4..6].reverse();
    g[6..8].reverse();
    g
}

fn nombrar(c: &mut Carga, de_go: Vec<go::Funcion>) {
    let mut n: FxHashMap<u64, String> = FxHashMap::default();
    // Gana el último en escribir: importaciones, símbolos, Go y por último la depuración, que trae el nombre cualificado.
    for i in &c.bin.importaciones {
        if let Some(t) = i.trampolin {
            n.insert(t, i.nombre.clone());
        }
    }
    // Entre alias se prefiere el global y el que no empieza por guion bajo.
    let mut mejor: FxHashMap<u64, (bool, usize)> = FxHashMap::default();
    for s in c.bin.simbolos.iter().filter(|s| s.es_funcion) {
        let p = (!s.exportado, s.original.len() - s.original.trim_start_matches('_').len());
        if mejor.get(&s.dir).is_none_or(|m| p < *m) {
            mejor.insert(s.dir, p);
            n.insert(s.dir, s.nombre.clone());
        }
    }
    n.extend(de_go.into_iter().filter(|f| !f.nombre.is_empty()).map(|f| (f.dir, f.nombre)));
    if let Some(d) = &c.bin.depuracion {
        for f in d.funciones.iter().filter(|f| !f.nombre.is_empty()) {
            n.entry(f.dir).or_insert_with(|| f.nombre.clone());
        }
    }
    for f in &mut c.bin.funciones {
        f.nombre = n.remove(&f.dir);
    }
}
