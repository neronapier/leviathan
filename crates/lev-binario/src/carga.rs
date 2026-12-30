//! Estado común a los tres lectores mientras construyen la imagen en memoria.

use crate::modelo::*;
use rustc_hash::FxHashMap;
use std::borrow::Cow;

#[derive(Clone, Debug)]
pub struct Semilla {
    pub dir: u64,
    pub fin: Option<u64>,
    pub origen: Origen,
}

/// Función o trozo de función según `.eh_frame` o `.pdata`.
#[derive(Clone, Debug)]
pub struct Rango {
    pub dir: u64,
    pub fin: u64,
    pub origen: Origen,
    /// Su marco no es el de una entrada normal: suele ser un trozo `.cold`.
    pub sospechoso: bool,
    /// Función a la que pertenece, si el formato lo dice.
    pub padre: Option<u64>,
}

#[derive(Default)]
pub struct Carga<'a> {
    pub bin: Binario,
    pub semillas: Vec<Semilla>,
    pub fragmentos: Vec<Fragmento>,
    /// Valores de punteros reubicados: apuntan a código o datos con certeza.
    pub punteros: Vec<u64>,
    /// Si es falso no hay reubicaciones y los datos deben explorarse palabra a palabra.
    pub punteros_precisos: bool,
    /// Zonas de PLT o `__stubs`: contienen trampolines, no funciones.
    pub trampolines: Vec<(u64, u64)>,
    /// Zonas ejecutables que son datos y no código.
    pub no_codigo: Vec<(u64, u64)>,
    pub got: Option<u64>,
    /// Funciones que eligen a otra al cargar el programa, por su dirección, y la función que se obtiene con ellas.
    pub resolutores: Vec<(u64, String)>,
    /// Ranuras que se rellenan con lo que elige un resolutor, y ese resolutor.
    pub elegidas: Vec<(u64, u64)>,
    /// Ranuras de la PLT que el cargador rellena con una función del propio programa.
    pub enlazadas: FxHashMap<u64, u64>,
    /// MIPS sin `abicalls`: `gp` vale lo mismo en todo el programa, aunque haya una GOT.
    pub gp_fijo: bool,
    /// Inicios de función de ARM que no dicen si son de A32 o de Thumb.
    pub sin_modo: Vec<u64>,
    /// Rangos que declaran los datos de excepciones.
    pub rangos: Vec<Rango>,
    /// `.eh_frame` (dirección, longitud).
    pub eh_frame: Vec<(u64, u64)>,
    pub depuracion: FxHashMap<&'static str, Cow<'a, [u8]>>,
    presupuesto: u64,
}

pub const SECCIONES_DWARF: [&str; 12] = [
    "debug_abbrev", "debug_addr", "debug_aranges", "debug_info", "debug_line", "debug_line_str", "debug_loc",
    "debug_loclists", "debug_ranges", "debug_rnglists", "debug_str", "debug_str_offsets",
];

/// Nombre canónico de una sección DWARF, venga de ELF (`.debug_x`), COFF o Mach-O (`__debug_x`, cortado a 16 letras).
pub fn seccion_dwarf(nombre: &str) -> Option<&'static str> {
    let n = nombre.trim_start_matches(['.', '_']);
    let n = n.strip_prefix('z').filter(|r| r.starts_with("debug_")).unwrap_or(n);
    SECCIONES_DWARF.into_iter().find(|s| *s == n || (n == "debug_str_offs" && *s == "debug_str_offsets"))
}

impl<'a> Carga<'a> {
    pub fn nueva(bytes: usize) -> Self {
        // Secciones solapadas de un archivo hostil podrían multiplicar la memoria: se acota a varias copias del archivo.
        Carga { presupuesto: bytes as u64 * 4 + (16 << 20), ..Default::default() }
    }

    pub fn nota(&mut self, t: impl Into<String>) {
        let t = t.into();
        if self.bin.notas.len() < 200 && !self.bin.notas.contains(&t) {
            self.bin.notas.push(t);
        }
    }

    pub fn region(&mut self, nombre: impl Into<String>, dir: u64, datos: &[u8], tam: u64, (r, w, x): (bool, bool, bool)) {
        if tam == 0 {
            return;
        }
        let nombre = nombre.into();
        // El margen permite sumar tamaños pequeños a cualquier dirección válida sin desbordar.
        if dir.checked_add(tam).is_none_or(|f| f > u64::MAX - (1 << 24)) {
            return self.nota(format!("región {nombre} fuera del espacio de direcciones: se omite"));
        }
        let datos = &datos[..datos.len().min(tam as usize)];
        if datos.len() as u64 > self.presupuesto {
            return self.nota(format!("región {nombre} omitida: el archivo repite sus bytes en demasiadas regiones"));
        }
        self.presupuesto -= datos.len() as u64;
        self.bin.regiones.push(Region { nombre, dir, datos: datos.to_vec(), tam, r, w, x });
    }

    /// Ordena las regiones y recorta las que se solapan.
    pub fn ordenar_regiones(&mut self) {
        self.bin.regiones.sort_by_key(|r| (r.dir, r.tam));
        let mut fin = 0;
        let mut recortadas = 0;
        self.bin.regiones.retain_mut(|r| {
            if r.dir < fin {
                recortadas += 1;
                let quita = fin - r.dir;
                if quita >= r.tam {
                    return false;
                }
                r.dir = fin;
                r.tam -= quita;
                r.datos.drain(..(quita as usize).min(r.datos.len()));
            }
            fin = r.fin();
            true
        });
        if recortadas > 0 {
            self.nota(format!("{recortadas} regiones solapadas, recortadas"));
        }
    }

    pub fn escribir(&mut self, dir: u64, b: &[u8]) -> bool {
        let i = self.bin.regiones.partition_point(|r| r.dir <= dir);
        let Some(r) = i.checked_sub(1).map(|i| &mut self.bin.regiones[i]) else { return false };
        let p = (dir - r.dir) as usize;
        if r.tam.saturating_sub(dir - r.dir) < b.len() as u64 {
            return false;
        }
        match r.datos.get_mut(p..p + b.len()) {
            Some(d) => {
                d.copy_from_slice(b);
                true
            }
            None => false,
        }
    }

    pub fn escribir_puntero(&mut self, dir: u64, v: u64) -> bool {
        let n = self.bin.arquitectura.bytes_puntero();
        if self.bin.mayor { self.escribir(dir, &v.to_be_bytes()[8 - n..]) } else { self.escribir(dir, &v.to_le_bytes()[..n]) }
    }

    pub fn semilla(&mut self, dir: u64, fin: Option<u64>, origen: Origen) {
        self.semillas.push(Semilla { dir, fin: fin.filter(|f| *f > dir), origen });
    }

    pub fn simbolo(&mut self, original: String, dir: u64, tam: u64, es_funcion: bool, exportado: bool) {
        self.bin.simbolos.push(Simbolo { nombre: String::new(), original, dir, tam, es_funcion, exportado });
    }

    pub fn importacion(&mut self, original: String, biblioteca: String, ranura: Option<u64>, trampolin: Option<u64>) {
        self.bin.importaciones.push(Importacion { nombre: String::new(), original, biblioteca, ranura, trampolin });
    }
}
