//! Límite de trabajo por método. Se cuenta en pasos, no en tiempo: el resultado no depende del equipo ni de su carga.

use std::cell::Cell;

/// Más de diez veces lo que gasta el método más costoso de los JAR de Ghidra y del JDK (29 millones); son pocos segundos.
const MAXIMO: u64 = 400_000_000;

thread_local!(static GASTADOS: Cell<u64> = const { Cell::new(0) });

/// Empieza un método; los cuerpos de sus lambdas gastan de la misma cuenta.
pub fn iniciar() {
    GASTADOS.with(|g| g.set(0));
}

fn gastados() -> u64 {
    GASTADOS.with(|g| g.get())
}

pub fn sumar(n: usize) {
    GASTADOS.with(|g| g.set(g.get().saturating_add(n as u64)));
}

pub fn gastar(n: usize) -> Result<(), String> {
    sumar(n);
    if gastados() > MAXIMO { Err("demasiado complejo: se agotó el límite de pasos".into()) } else { Ok(()) }
}
