//! Tipos que comparten los motores de Leviathan.
pub use lev_grafo as grafo;

/// Archivo de código recuperado. `ruta` es relativa, con «/» y sin componentes «..».
#[derive(Clone, Debug, PartialEq)]
pub struct Archivo {
    pub ruta: String,
    pub texto: String,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Salida {
    pub lenguaje: &'static str,
    pub archivos: Vec<Archivo>,
    /// Lo que no se pudo recuperar, dicho con claridad.
    pub notas: Vec<String>,
    /// Lo que se sabe del programa. Los archivos se citan por su `ruta`.
    pub grafo: lev_grafo::Obra,
}

/// Hilos propios de un motor, con la pila que necesita. Uno por motor, en un `static`.
pub struct Hilos {
    pila: usize,
    grupo: std::sync::OnceLock<Result<rayon::ThreadPool, String>>,
}

impl Hilos {
    pub const fn con_pila(pila: usize) -> Self {
        Hilos { pila, grupo: std::sync::OnceLock::new() }
    }
    /// Ejecuta `f` en el grupo y espera. Se puede llamar desde cualquier hilo, también desde otro grupo de rayon.
    ///
    /// `ThreadPool::install` no sirve para eso: el hilo ajeno que espera roba mientras tanto otras tareas de su
    /// grupo, y las llamadas se apilan unas sobre otras hasta agotar su pila. Aquí espera un hilo intermedio.
    pub fn ejecutar<R: Send>(&self, f: impl FnOnce() -> R + Send) -> Result<R, String> {
        let g = self.grupo.get_or_init(|| rayon::ThreadPoolBuilder::new().stack_size(self.pila).build().map_err(|e| e.to_string()));
        let g = g.as_ref().map_err(|e| format!("no se pudieron crear hilos: {e}"))?;
        if g.current_thread_index().is_some() {
            return Ok(f());
        }
        std::thread::scope(|s| {
            let h = std::thread::Builder::new().stack_size(256 << 10).spawn_scoped(s, || g.install(f)).map_err(|e| format!("no se pudo crear un hilo: {e}"))?;
            h.join().map_err(|_| "fallo interno del motor".to_string())
        })
    }
}

#[cfg(test)]
mod pruebas {
    use super::Hilos;
    use rayon::prelude::*;

    #[test]
    fn llamadas_desde_otro_grupo() {
        static H: Hilos = Hilos::con_pila(8 << 20);
        let dentro = std::sync::atomic::AtomicUsize::new(0);
        let r: usize = (0..2000usize).into_par_iter().map(|i| {
            thread_local!(static ABIERTAS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) });
            ABIERTAS.with(|a| a.set(a.get() + 1));
            // Con `install` este hilo empezaría aquí otras llamadas antes de terminar la suya.
            let v = H.ejecutar(|| (0..100usize).into_par_iter().map(|x| H.ejecutar(|| x).unwrap()).sum::<usize>()).unwrap();
            ABIERTAS.with(|a| { dentro.fetch_max(a.get(), std::sync::atomic::Ordering::Relaxed); a.set(a.get() - 1) });
            v + i - i
        }).sum();
        assert_eq!(r, 2000 * 4950);
        assert_eq!(dentro.into_inner(), 1);
        assert!(H.ejecutar(|| panic!("a propósito")).map(|()| ()).is_err());
    }
}
