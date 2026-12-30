//! Reconoce el motor de un juego por lo que contienen sus archivos y abre sus contenedores.
//! No ejecuta nada, no sortea cifrado ni protección y trata todos los archivos como hostiles. Lo que Unreal, Godot y
//! Cocos cifran solo se abre con la clave que dé el usuario.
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

pub use arbol::{Arbol, Carpeta, ConClave, Memoria, Suelto};
use lev_paquetes::Pega;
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
    /// Queda algo cifrado que se abriría con una clave, y qué pasa con la que se ha dado.
    pub clave: Option<Pega>,
}
impl Informe {
    /// Por qué no se abre algo de `r`; si es por la clave, también para quien la pide.
    fn falla(&mut self, r: &str, e: &str) {
        self.pega(Pega::de(e));
        self.nota(format!("{r}: {}{e}", if e.starts_with("está cifrado") { "el índice " } else { "" }));
    }
    /// Lo mismo, para varios archivos de `r`.
    fn cifrados(&mut self, r: &str, n: usize, e: &str) {
        self.pega(Pega::de(e));
        self.nota(format!("{r}: {n} archivos cifrados, sin abrir: {}", e.strip_prefix("está cifrado: ").unwrap_or(e)));
    }
    fn pega(&mut self, p: Option<Pega>) { self.clave = self.clave.max(p) }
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
