//! Reconoce el motor de un juego por lo que contienen sus archivos y abre sus contenedores.
//! No ejecuta nada, no sortea cifrado ni protección y trata todos los archivos como hostiles.
#![forbid(unsafe_code)]

mod arbol;
mod catalogo;
mod cocos;
mod cry;
mod deteccion;
pub mod gamemaker;
mod gltf;
pub mod godot;
mod guiones;
mod junto;
#[cfg(not(feature = "libre"))]
pub mod kraken;
pub mod renpy;
pub mod rpgmaker;
mod source;
pub mod unity;
pub mod unreal;
mod util;

pub use arbol::{Arbol, Carpeta, Memoria, Suelto};
pub use deteccion::{Deteccion, Motor, detectar};
pub use junto::junto;

/// Archivo recuperado. `ruta` es relativa, con «/» y sin «..».
#[derive(Clone, Debug, PartialEq)]
pub struct Extraido {
    pub ruta: String,
    pub datos: Vec<u8>,
}
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Informe {
    /// Lo que no se pudo recuperar, dicho con claridad.
    pub notas: Vec<String>,
}
impl Informe {
    fn nota(&mut self, t: impl Into<String>) {
        let t = t.into();
        if !self.notas.contains(&t) {
            self.notas.push(t);
        }
    }
}

/// Abre todos los contenedores reconocidos y entrega cada archivo a `salida`, siempre en el mismo orden.
pub fn extraer(a: &dyn Arbol, salida: &mut dyn FnMut(Extraido)) -> Informe {
    let mut inf = Informe::default();
    unity::extraer(a, &mut inf, salida);
    godot::extraer(a, &mut inf, salida);
    renpy::extraer(a, &mut inf, salida);
    unreal::extraer(a, &mut inf, salida);
    gamemaker::extraer(a, &mut inf, salida);
    rpgmaker::extraer(a, &mut inf, salida);
    cocos::extraer(a, &mut inf, salida);
    source::extraer(a, &mut inf, salida);
    cry::extraer(a, &mut inf, salida);
    inf
}
