//! Envoltorios y variantes de un ensamblado: Webcil, ReadyToRun, NativeAOT e IL retirado.

use crate::meta::t;
use crate::modulo::Modulo;
use crate::paquete::{buscar, es_plantilla, lanzador, paquete};
use crate::pe::{Pe, Seccion, u16_en, u32_en};

/// Lo que se dice de un método cuyo cuerpo ya no está en el ensamblado.
pub const SIN_IL: &str = "el ensamblado no conserva su IL";

/// Ensamblado Webcil, suelto o dentro del módulo WebAssembly con que lo sirve Blazor.
pub fn webcil(datos: &[u8]) -> Option<Result<Pe<'_>, String>> {
    let d = if datos.starts_with(b"\0asm") { segmento_webcil(datos)? } else { datos };
    d.starts_with(b"WbIL").then(|| leer_webcil(d))
}

fn leer_webcil(d: &[u8]) -> Result<Pe<'_>, String> {
    let mal = || "Webcil truncado".to_string();
    let version = u16_en(d, 4).ok_or_else(mal)?;
    // La versión 1 añade un campo de 4 bytes a la cabecera.
    let tabla = match version {
        0 => 28,
        1 => 32,
        v => return Err(format!("versión de Webcil desconocida ({v})")),
    };
    let n = u16_en(d, 8).ok_or_else(mal)? as usize;
    let rva_cli = u32_en(d, 12).ok_or_else(mal)?;
    let mut secciones = Vec::new();
    for i in 0..n {
        let p = tabla + i * 16;
        let c = |k| u32_en(d, p + k).ok_or_else(mal);
        secciones.push(Seccion { tam_virtual: c(0)?, rva: c(4)?, tam: c(8)?, pos: c(12)? });
    }
    let mut r = Pe { datos: d, secciones, es_dll: true, subsistema: 3, maquina: 0, cli: 0, webcil: true };
    r.cli = r.posicion(rva_cli).ok_or("la cabecera CLI del Webcil apunta fuera del archivo")?;
    Ok(r)
}

/// Segmento de datos que contiene el Webcil.
fn segmento_webcil(d: &[u8]) -> Option<&[u8]> {
    let mut p = 8;
    while p < d.len() {
        let id = d[p];
        p += 1;
        let tam = leb(d, &mut p)?;
        let fin = p.checked_add(tam)?.min(d.len());
        if id != 11 {
            p = fin;
            continue;
        }
        let n = leb(d, &mut p)?;
        for _ in 0..n.min(1000) {
            // Solo interesan los segmentos pasivos, que no llevan dirección.
            if leb(d, &mut p)? != 1 {
                return None;
            }
            let largo = leb(d, &mut p)?;
            let s = d.get(p..p.checked_add(largo)?)?;
            if s.starts_with(b"WbIL") {
                return Some(s);
            }
            p += largo;
        }
        return None;
    }
    None
}

fn leb(d: &[u8], p: &mut usize) -> Option<usize> {
    let mut v = 0u64;
    for i in 0..5 {
        let b = *d.get(*p)?;
        *p += 1;
        v |= ((b & 0x7f) as u64) << (7 * i);
        if b & 0x80 == 0 {
            return usize::try_from(v).ok();
        }
    }
    None
}

/// Si los bytes son de .NET pero no llevan un ensamblado que decompilar, qué son.
pub fn aviso(d: &[u8]) -> Option<String> {
    let nativo = d.starts_with(b"MZ") || d.starts_with(b"\x7fELF") || matches!(u32_en(d, 0), Some(0xfeed_facf | 0xfeed_face | 0xbeba_feca));
    if !nativo {
        return None;
    }
    if let Some(p) = paquete(d) {
        return Some(match p {
            Ok(v) => format!("ejecutable de archivo único de .NET con {} archivos dentro: hay que extraerlos y decompilar sus ensamblados", v.len()),
            Err(e) => format!("ejecutable de archivo único de .NET dañado: {e}"),
        });
    }
    if let Some(n) = lanzador(d) {
        return Some(format!("lanzador nativo de .NET (apphost), sin código de la aplicación: carga «{}»", n.escape_debug()));
    }
    if es_plantilla(d) {
        return Some("plantilla del lanzador nativo de .NET (apphost), sin ninguna DLL asignada".into());
    }
    // El depurador localiza el entorno de ejecución por ese símbolo; las secciones son propias del compilador ILC.
    let marca = |s: &[u8]| buscar(d, s, 0).is_some();
    if marca(b"DotNetRuntimeDebugHeader") && (marca(b"__managedcode") || marca(b".managed\0") || marca(b".dotnet_eh_table")) {
        return Some("ejecutable compilado con NativeAOT: solo contiene código máquina; no lleva IL ni metadatos .NET que decompilar a C#".into());
    }
    None
}

impl Modulo<'_> {
    /// ¿Debería el método llevar IL y no lo lleva?
    pub fn sin_il(&self, f: u32) -> bool {
        let me = &self.meta;
        let (rva, imp, fl) = (me.celda(t::METHOD, f, 0), me.celda(t::METHOD, f, 1), me.celda(t::METHOD, f, 2));
        // Abstractos, P/Invoke y los que pone el entorno de ejecución.
        if fl & 0x2400 != 0 || imp & 0x1003 != 0 || rva == 0 && self.tiene_attr(t::METHOD, f, "UnsafeAccessorAttribute") {
            return false;
        }
        // Las herramientas que retiran el IL dejan la dirección a cero o el cuerpo relleno de ceros.
        rva == 0 || self.pe.posicion(rva).is_some_and(|p| self.pe.datos.get(p) == Some(&0))
    }

    /// Qué tiene de particular el ensamblado, para las notas.
    pub fn particularidades(&self) -> Vec<String> {
        let mut v = Vec::new();
        let d = self.pe.datos;
        if self.pe.webcil {
            v.push("ensamblado en formato Webcil (Blazor / WebAssembly)".to_string());
        }
        let vacio = self.meta.filas(t::METHOD) == 0 && self.meta.filas(t::TYPEDEF) <= 1;
        let nativa = u32_en(d, self.pe.cli + 64).filter(|r| *r != 0).and_then(|r| self.pe.posicion(r));
        if let Some(p) = nativa.filter(|p| !vacio && d.get(*p..p + 4) == Some(b"RTR\0")) {
            let (a, b) = (u16_en(d, p + 4).unwrap_or(0), u16_en(d, p + 6).unwrap_or(0));
            let compuesta = u32_en(d, p + 8).unwrap_or(0) & 0x20 != 0;
            let que = if compuesta { "su código nativo está en una imagen compuesta aparte" } else { "lleva además código nativo" };
            v.push(format!("ensamblado ReadyToRun {a}.{b} ({que}); se decompila su IL, que es el que manda"));
        }
        if self.tiene_attr(t::ASSEMBLY, 1, "ReferenceAssemblyAttribute") {
            v.push("ensamblado de referencia: solo describe firmas; los cuerpos `throw null` no son los de la biblioteca real".into());
        }
        if vacio && self.pe.maquina != 0 {
            v.push(if self.exporta(b"RTR_HEADER\0") {
                "imagen ReadyToRun compuesta: solo tiene código nativo; el IL está en los ensamblados que la acompañan".into()
            } else {
                "el ensamblado no define tipos ni métodos (de recursos o de reenvío)".into()
            });
        }
        v
    }

    fn exporta(&self, n: &[u8]) -> bool {
        // La tabla de exportación de estas imágenes solo tiene ese nombre.
        self.pe.secciones.iter().any(|s| s.tam < 4096 && self.pe.datos.get(s.pos as usize..(s.pos as usize).saturating_add(s.tam as usize)).is_some_and(|x| buscar(x, n, 0).is_some()))
    }
}
