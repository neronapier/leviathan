//! Tipos que comparten los motores de Leviathan.
pub use lev_grafo as grafo;
pub use lev_grafo::renombrar::{Pedidos, Rechazos};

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

impl Salida {
    /// Cambia nombres en el código ya escrito (Python, Lua, C, y las variables de los métodos en Java y C#). Devuelve lo que
    /// no se ha podido cambiar, con su motivo.
    pub fn renombrar(&mut self, pedidos: &Pedidos) -> Rechazos {
        let mut v: Vec<(&str, &mut String)> = self.archivos.iter_mut().map(|a| (a.ruta.as_str(), &mut a.texto)).collect();
        let (no, notas) = lev_grafo::escrito::renombrar(&mut v, &mut self.grafo, pedidos);
        self.notas.extend(notas);
        no
    }
    /// Las variables de cada función, en el orden en que se declaran.
    fn variables(&self, funciones: &[&str]) -> std::collections::BTreeMap<String, Vec<String>> {
        let mut r = std::collections::BTreeMap::new();
        let nodos = self.grafo.nodos();
        let archivos: std::collections::BTreeSet<u32> = funciones.iter().filter_map(|f| Some(nodos[self.grafo.hay(f)? as usize].archivo)).collect();
        for a in archivos {
            let Some(x) = self.grafo.ver(a).and_then(|n| self.archivos.iter().find(|x| x.ruta == n.nombre)) else { continue };
            for v in lev_grafo::escrito::variables(&x.ruta, &x.texto, nodos.iter().filter(|n| n.archivo == a)) {
                if let Some((f, n)) = lev_grafo::renombrar::de_local(&v.id) { r.entry(f.to_string()).or_insert_with(Vec::new).push(n.to_string()) }
            }
        }
        r
    }
}

/// Decompila con los nombres del usuario: `motor` pone los de clases, métodos y campos, y aquí se cambian los de las variables
/// de cada método, que solo existen en el código escrito.
pub fn con_variables(pedidos: &Pedidos, motor: impl Fn(&Pedidos) -> Result<(Salida, Rechazos), String>) -> Result<(Salida, Rechazos), String> {
    let (suyas, resto): (Pedidos, Pedidos) = pedidos.clone().into_iter().partition(|p| p.0.starts_with("v@"));
    let (mut s, mut no) = motor(&resto)?;
    if suyas.is_empty() { return Ok((s, no)) }
    if resto.is_empty() { no.extend(s.renombrar(&suyas)); return Ok((s, no)) }
    // Una variable puede llamarse según su clase, que quizá ya se llame de otra forma: es la que ocupa el mismo lugar.
    let funciones: Vec<&str> = suyas.keys().filter_map(|i| lev_grafo::renombrar::de_local(i)).map(|x| x.0).collect();
    let (antes, ahora) = (motor(&Pedidos::new())?.0.variables(&funciones), s.variables(&funciones));
    let mut de = Pedidos::new();
    let mut ahora_pide = Pedidos::new();
    for (id, n) in &suyas {
        let Some((f, x)) = lev_grafo::renombrar::de_local(id) else { continue };
        let nuevo = match (antes.get(f), ahora.get(f)) { (Some(a), Some(b)) if a.len() == b.len() => a.iter().position(|y| y == x).map(|k| b[k].clone()), _ => None }.unwrap_or_else(|| x.to_string());
        let nuevo = lev_grafo::renombrar::local(f, &nuevo);
        de.insert(nuevo.clone(), id.clone());
        ahora_pide.insert(nuevo, n.clone());
    }
    no.extend(s.renombrar(&ahora_pide).into_iter().map(|(i, m)| (de.get(&i).cloned().unwrap_or(i), m)));
    Ok((s, no))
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
