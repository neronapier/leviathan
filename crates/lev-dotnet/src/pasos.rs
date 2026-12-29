//! Límite de trabajo por método. Se cuenta en nodos recorridos, no en tiempo: el resultado no depende del equipo.
//!
//! Los recorridos de árboles son la base de todas las fases; contando ahí se acota cualquiera que se repita de más con
//! una entrada preparada para ello, sin que cada fase tenga que poder fallar.

use std::cell::Cell;

/// Diez veces lo que gasta el método más costoso del SDK de .NET, 34 millones (lo dice `examples/corpus`).
pub const MAXIMO: u64 = 350_000_000;

thread_local!(static QUEDAN: Cell<u64> = const { Cell::new(u64::MAX) });

/// Lo que se lanza al agotar el límite. Lo recoge `limitar`; no pasa por el aviso de `panic`.
struct Agotado;

#[inline]
pub fn paso() {
    let n = QUEDAN.get();
    if n == 0 {
        agotar();
    }
    QUEDAN.set(n - 1);
}

#[cold]
fn agotar() -> ! {
    // Lo que se ejecute al deshacer la pila ya no cuenta.
    QUEDAN.set(u64::MAX);
    std::panic::resume_unwind(Box::new(Agotado))
}

/// Ejecuta el trabajo de un método: ni agotar el límite ni un fallo interno impiden recuperar los demás.
pub fn limitar<R>(f: impl FnOnce() -> Result<R, String>) -> Result<R, String> {
    let antes = QUEDAN.replace(MAXIMO);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    MAS_CARO.fetch_max(MAXIMO.saturating_sub(QUEDAN.get()), std::sync::atomic::Ordering::Relaxed);
    QUEDAN.set(antes);
    r.unwrap_or_else(|e| {
        if e.is::<Agotado>() {
            return Err("demasiado complejo: se agotó el límite de pasos".into());
        }
        let s = e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
        Err(format!("error interno: {}", s.lines().next().unwrap_or("")))
    })
}

/// Pasos del método más costoso hasta ahora; solo para ajustar el límite.
pub static MAS_CARO: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
