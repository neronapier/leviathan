//! Nivel de evidencia de cada función decompilada.
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Nivel {
    /// No se pudo obtener C.
    N0,
    /// Sin diferencias observadas, pero sin evidencia suficiente.
    N1,
    /// Sin diferencias con cobertura completa y sin dudas pendientes.
    N2,
    /// Demostrado: el C equivale a las instrucciones para toda entrada, bajo `lev_logica::funciones::SUPUESTOS`.
    N3,
}

#[derive(Clone)]
pub struct Opciones {
    pub entradas: usize,
    pub min_validas: usize,
    pub min_cobertura: f64,
    /// Reescribir divisiones por constante, MBA y demás modismos con reglas demostradas, antes de generar el C.
    pub saturar: bool,
    /// Intentar demostrar cada función sin diferencias, para darle el nivel N3.
    pub demostrar: bool,
    /// Tratar el archivo como código máquina sin formato.
    pub bruto: Option<crate::bruto::Bruto>,
    /// La que ha dado el usuario para lo que esté cifrado. No se guarda en ningún sitio.
    pub clave: Option<lev_paquetes::Clave>,
}
impl Default for Opciones {
    // Valores provisionales: se calibrarán en el estudio piloto.
    fn default() -> Self {
        Self { entradas: 200, min_validas: 30, min_cobertura: 1.0, saturar: false, demostrar: true, bruto: None, clave: None }
    }
}

#[derive(Serialize, Deserialize, Clone)]
pub struct Informe {
    pub nombre: String,
    pub direccion: String,
    pub nivel: Nivel,
    /// Hay un contraejemplo: el código decompilado NO equivale al original.
    pub diverge: bool,
    pub contraejemplo: Option<String>,
    /// Motivos por los que no se concede un nivel mayor.
    pub limitaciones: Vec<String>,
    pub entradas_validas: usize,
    /// Parte de las instrucciones del original que ejecutaron las entradas válidas.
    pub cobertura: f64,
    /// Lo que ha puesto el usuario en esta función, y lo que no se ha podido aplicar.
    pub correcciones: Vec<String>,
}
impl Informe {
    pub fn nuevo(nombre: String, dir: u64, r: Result<lev_nucleo::verificar::Resultado, String>, op: &Opciones) -> Self {
        let mut i = Informe { nombre, direccion: format!("0x{dir:x}"), nivel: Nivel::N0, diverge: false, contraejemplo: None, limitaciones: vec![], entradas_validas: 0, cobertura: 0.0, correcciones: vec![] };
        match r {
            Err(e) => i.limitaciones.push(e),
            Ok(r) => {
                (i.entradas_validas, i.cobertura) = (r.validas as usize, r.cobertura);
                i.limitaciones = lev_nucleo::verificar::limitaciones(&r, op.min_validas as u32, op.min_cobertura);
                (i.diverge, i.contraejemplo) = (r.dif.is_some(), r.dif);
                i.nivel = if i.limitaciones.is_empty() && !i.diverge { Nivel::N2 } else { Nivel::N1 };
            }
        }
        i
    }
    /// Anota el resultado de intentar la demostración. Que no se consiga no cambia nada.
    pub fn demostrada(&mut self, r: Result<(), String>) {
        match r {
            // Una demostración no tapa una diferencia observada: si se contradicen, algo falla y se dice.
            Ok(()) if self.diverge => self.limitaciones.push("se demostró equivalente, pero la ejecución encontró una diferencia: hay un error en la herramienta".into()),
            // Lo que es un fallo de la herramienta no lo arregla una demostración hecha con ella.
            Ok(()) if self.limitaciones.iter().any(|x| x.starts_with(lev_nucleo::verificar::ERROR_INTERNO)) => {}
            Ok(()) if self.nivel != Nivel::N0 => {
                self.nivel = Nivel::N3;
                self.limitaciones.clear();
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn un_error_interno_no_lo_borra_una_demostracion() {
        let con = |dudas: Vec<String>| {
            let r = lev_nucleo::verificar::Resultado { dudas, validas: 40, cobertura: 1.0, decisiones: 1.0, ..Default::default() };
            let mut i = Informe::nuevo("f".into(), 0, Ok(r), &Opciones::default());
            i.demostrada(Ok(()));
            i.nivel
        };
        assert!(con(vec!["una duda".into()]) == Nivel::N3);
        assert!(con(vec![format!("{}, tipos", lev_nucleo::verificar::ERROR_INTERNO)]) == Nivel::N1);
    }
}
