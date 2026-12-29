//! Nombres legibles de C++, Rust, MSVC y Swift. El original se conserva siempre aparte.

use crate::modelo::*;
use rayon::prelude::*;

/// Nombre tal como lo escribió el programador, o el mismo texto si no está decorado.
pub fn legible(n: &str, formato: Formato, arq: Arquitectura) -> String {
    // Un nombre desmesurado solo puede venir de un archivo hostil y los traductores son recursivos.
    if n.len() > 4096 {
        return n.to_string();
    }
    let sin = sin_adorno(n, formato, arq);
    decorado(sin).unwrap_or_else(|| sin.to_string())
}

/// Quita lo que añade el formato y no el lenguaje: el `_` inicial de Mach-O y las marcas de Windows de 32 bits.
pub fn sin_adorno(n: &str, formato: Formato, arq: Arquitectura) -> &str {
    match (formato, arq) {
        (Formato::MachO, _) => n.strip_prefix('_').unwrap_or(n),
        (Formato::Pe | Formato::Coff, Arquitectura::X86) => {
            if n.starts_with('?') {
                return n;
            }
            // `_nombre`, `_nombre@8` (stdcall) y `@nombre@8` (fastcall).
            let s = n.strip_prefix(['_', '@']).unwrap_or(n);
            match s.rsplit_once('@') {
                Some((a, b)) if !a.is_empty() && !b.is_empty() && b.bytes().all(|c| c.is_ascii_digit()) => a,
                _ => s,
            }
        }
        (Formato::Elf, _) => n.split_once('@').map_or(n, |p| if p.0.is_empty() { n } else { p.0 }),
        _ => n,
    }
}

fn decorado(n: &str) -> Option<String> {
    let n = n.strip_prefix("__imp_").unwrap_or(n);
    if n.starts_with('?') || n.starts_with(".?A") {
        let f = msvc_demangler::DemangleFlags::llvm();
        return msvc_demangler::demangle(n, f).ok().filter(|t| !t.is_empty());
    }
    let nucleo = n.trim_start_matches('_');
    if nucleo.starts_with("$s") || nucleo.starts_with("$S") || nucleo.starts_with("T0") {
        return crate::swift::legible(nucleo);
    }
    if !nucleo.starts_with(['Z', 'R']) || nucleo.len() == n.len() {
        return None;
    }
    // La forma antigua de Rust también es C++ válido: se prueba primero, pero solo acepta la que lleva su resumen `17h…`.
    if let Ok(d) = rustc_demangle::try_demangle(n)
        && (nucleo.starts_with('R') || n.contains("17h"))
    {
        return Some(format!("{d:#}"));
    }
    let n = if n.starts_with("__Z") { &n[1..] } else { n };
    let op = cpp_demangle::DemangleOptions::new().recursion_limit(96);
    cpp_demangle::Symbol::new_with_options(n, &cpp_demangle::ParseOptions::default().recursion_limit(96)).ok()?.demangle_with_options(&op).ok().filter(|t| !t.is_empty() && t.len() < 1 << 16)
}

pub fn traducir(b: &mut Binario) {
    let (f, a) = (b.formato, b.arquitectura);
    b.simbolos.par_iter_mut().for_each(|s| s.nombre = legible(&s.original, f, a));
    b.importaciones.par_iter_mut().for_each(|s| s.nombre = legible(&s.original, f, a));
}
