//! Lo necesario para escribir un plugin de Leviathan en Rust, sin dependencias. Ejemplo completo: `plugins/pico8`.

pub struct Ficha {
    pub nombre: &'static str,
    pub lenguaje: &'static str,
    pub compilador: &'static str,
    pub salida: &'static str,
    pub formatos: &'static [&'static str],
}
#[derive(Default)]
pub struct Salida {
    /// Ruta relativa y texto de cada archivo.
    pub archivos: Vec<(String, String)>,
    /// Lo que no se pudo recuperar.
    pub notas: Vec<String>,
}

fn cita(t: &str, s: &mut String) {
    s.push('"');
    for c in t.chars() {
        match c {
            '"' => s.push_str("\\\""),
            '\\' => s.push_str("\\\\"),
            c if (c as u32) < 32 => s.push_str(&format!("\\u{:04x}", c as u32)),
            c => s.push(c),
        }
    }
    s.push('"');
}
fn lista<T>(v: &[T], s: &mut String, f: impl Fn(&T, &mut String)) {
    s.push('[');
    for (k, x) in v.iter().enumerate() {
        if k > 0 {
            s.push(',');
        }
        f(x, s);
    }
    s.push(']');
}
impl Ficha {
    pub fn json(&self) -> String {
        let mut s = String::new();
        for (k, v) in [("{\"nombre\":", self.nombre), (",\"lenguaje\":", self.lenguaje), (",\"compilador\":", self.compilador), (",\"salida\":", self.salida)] {
            s.push_str(k);
            cita(v, &mut s);
        }
        s.push_str(",\"formatos\":");
        lista(self.formatos, &mut s, |f, s| cita(f, s));
        s + "}"
    }
}
pub fn respuesta(r: Result<Salida, String>) -> String {
    let mut s = String::new();
    match r {
        Err(e) => {
            s.push_str("{\"error\":");
            cita(&e, &mut s);
        }
        Ok(r) => {
            s.push_str("{\"archivos\":");
            lista(&r.archivos, &mut s, |(ruta, texto), s| {
                s.push_str("{\"ruta\":");
                cita(ruta, s);
                s.push_str(",\"texto\":");
                cita(texto, s);
                s.push('}');
            });
            s.push_str(",\"notas\":");
            lista(&r.notas, &mut s, |n, s| cita(n, s));
        }
    }
    s + "}"
}
/// Entrega un texto a Leviathan. No se libera: la memoria del plugin se descarta al terminar.
pub fn entregar(s: String) -> i64 {
    let s = s.leak();
    ((s.as_ptr() as u64) << 32 | s.len() as u64) as i64
}
pub fn reservar(n: i32) -> i32 {
    vec![0u8; n as usize].leak().as_mut_ptr() as i32
}
/// # Safety
/// `p` y `n` deben ser una zona devuelta por [`reservar`]. Es lo que hace Leviathan.
pub unsafe fn bytes<'a>(p: i32, n: i32) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(p as usize as *const u8, n as usize) }
}

/// Declara el plugin: su ficha, `fn(principio: &[u8], total: u64) -> Option<usize>` (posición en `formatos`)
/// y `fn(&[u8]) -> Result<Salida, String>`.
#[macro_export]
macro_rules! plugin {
    ($ficha:expr, $reconocer:path, $decompilar:path) => {
        #[unsafe(no_mangle)]
        pub extern "C" fn lev_interfaz() -> i32 { 1 }
        #[unsafe(no_mangle)]
        pub extern "C" fn lev_ficha() -> i64 { $crate::entregar($ficha.json()) }
        #[unsafe(no_mangle)]
        pub extern "C" fn lev_reservar(n: i32) -> i32 { $crate::reservar(n) }
        #[unsafe(no_mangle)]
        pub extern "C" fn lev_reconocer(p: i32, n: i32, total: i64) -> i32 {
            $reconocer(unsafe { $crate::bytes(p, n) }, total as u64).map_or(0, |k: usize| k as i32 + 1)
        }
        #[unsafe(no_mangle)]
        pub extern "C" fn lev_decompilar(p: i32, n: i32) -> i64 {
            $crate::entregar($crate::respuesta($decompilar(unsafe { $crate::bytes(p, n) })))
        }
    };
}
