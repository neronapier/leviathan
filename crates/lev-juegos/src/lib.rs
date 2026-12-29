//! Reconoce el motor de un juego por lo que contienen sus archivos y abre sus contenedores.
//! No ejecuta nada, no sortea cifrado ni protección y trata todos los archivos como hostiles.
#![forbid(unsafe_code)]

mod arbol;
mod deteccion;
pub mod gamemaker;
pub mod godot;
pub mod renpy;
pub mod unity;
pub mod unreal;
mod util;

pub use arbol::{Arbol, Carpeta, Memoria};
pub use deteccion::{Deteccion, Motor, detectar};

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
    if detectar(a).iter().any(|d| d.motor == Motor::RpgMaker && !d.cifrado.is_empty()) {
        inf.nota("RPG Maker: hay recursos cifrados por el motor, que no se abren");
    }
    unity::extraer(a, &mut inf, salida);
    godot::extraer(a, &mut inf, salida);
    renpy::extraer(a, &mut inf, salida);
    unreal::extraer(a, &mut inf, salida);
    gamemaker::extraer(a, &mut inf, salida);
    inf
}
