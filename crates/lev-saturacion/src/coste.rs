//! Coste de lectura de una expresión, en décimas.
//!
//! Se parte de contar lo que hay que leer (un operando o un operador, una unidad) y se corrige con tres
//! observaciones: (1) lo que C no sabe escribir (mitad alta de un producto) obliga a una llamada o a
//! ampliar tipos; (2) las operaciones de bits y los desplazamientos piden pensar en binario, y mezclarlas
//! con aritmética (`mezcla`) es justo lo que hace opaca una MBA; (3) una constante grande que no es redonda, ni una
//! máscara, ni una potencia de dos (una constante mágica) no dice nada al lector. En cambio, negar una
//! comparación no cuesta: se escribe con la comparación contraria.
use crate::lengua::*;
use egg::{CostFunction, Id, Language};
use lev_nucleo::ir::{B, U, masc, signo};

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Pesos {
    pub hoja: u32,
    pub aritmetica: u32,
    pub bits: u32,
    pub desplaza: u32,
    pub extension: u32,
    pub eleccion: u32,
    pub alta: u32,
    pub constante_rara: u32,
    /// Operación de bits sobre el resultado de una aritmética, o al revés.
    pub mezcla: u32,
}
impl Default for Pesos {
    fn default() -> Self {
        Self { hoja: 10, aritmetica: 10, bits: 13, desplaza: 13, extension: 6, eleccion: 16, alta: 60, constante_rara: 25, mezcla: 6 }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Coste {
    pub v: u32,
    familia: Familia,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Familia {
    Neutra,
    /// Negarla sale gratis.
    Comparacion,
    Aritmetica,
    Bits,
}
pub fn rara(k: u64, w: u8) -> bool {
    let a = signo(k, w).unsigned_abs();
    let k = k & masc(w);
    // Redonda en decimal: tres cifras significativas como mucho. Que acabe en 0 no basta: una de cada diez
    // direcciones lo hace, y se prefería `~x * -8 + 5287000` a `x * 8 + 5287008`.
    let mut cifras = a;
    while cifras >= 1000 && cifras.is_multiple_of(10) {
        cifras /= 10;
    }
    let redonda = cifras < 1000;
    let tira = |x: u64| x & x.wrapping_add(1) == 0 || x.is_power_of_two() || (x | (x - 1)).wrapping_add(1) & x == 0;
    a > 0xffff && !redonda && !tira(k) && !tira(!k & masc(w))
}
impl Pesos {
    fn propio(&self, e: &E) -> u32 {
        match e.op {
            Op::K(k) => self.hoja + if rara(k, e.w) { self.constante_rara } else { 0 },
            Op::Hoja(_) => self.hoja,
            Op::Un(U::Neg) => self.aritmetica,
            Op::Un(U::Not) => if e.w == 1 { self.aritmetica } else { self.bits },
            // Quedarse con un bit se escribe `x & 1`.
            Op::Un(U::Trunc) if e.w == 1 => self.bits + self.hoja,
            Op::Un(U::Zext | U::Sext | U::Trunc) => self.extension,
            Op::Un(_) => 2 * self.aritmetica,
            Op::Bin(B::MulHU | B::MulHS) => self.alta,
            Op::Bin(B::And | B::Or | B::Xor) => if e.w == 1 { self.aritmetica } else { self.bits },
            Op::Bin(B::Shl | B::Shr | B::Sar) | Op::Rota => self.desplaza,
            Op::Bin(_) | Op::Div { .. } | Op::Resto { .. } => self.aritmetica,
            Op::Si => self.eleccion,
        }
    }
}
impl CostFunction<E> for Pesos {
    type Cost = Coste;
    fn cost<C: FnMut(Id) -> Coste>(&mut self, e: &E, mut costes: C) -> Coste {
        let mut v = self.propio(e);
        let familia = match e.op {
            Op::Bin(B::Eq | B::Ult | B::Slt) => Familia::Comparacion,
            _ if e.w == 1 => Familia::Neutra,
            Op::Bin(B::Add | B::Sub | B::Mul | B::MulHU | B::MulHS) | Op::Un(U::Neg) | Op::Div { .. } | Op::Resto { .. } => Familia::Aritmetica,
            Op::Bin(B::And | B::Or | B::Xor | B::Shl | B::Shr | B::Sar) | Op::Un(U::Not) | Op::Rota => Familia::Bits,
            _ => Familia::Neutra,
        };
        for (k, h) in e.children().iter().enumerate() {
            let c = costes(*h);
            if e.op == Op::Un(U::Not) && c.familia == Familia::Comparacion {
                // Algo más que nada, para que toda expresión cueste más que sus partes.
                return Coste { v: c.v.saturating_add(1), familia: Familia::Comparacion };
            }
            v = v.saturating_add(c.v);
            // La cantidad de un desplazamiento es un número, no un patrón de bits.
            let cantidad = k == 1 && matches!(e.op, Op::Bin(B::Shl | B::Shr | B::Sar) | Op::Rota);
            let opuestas = [(Familia::Aritmetica, Familia::Bits), (Familia::Bits, Familia::Aritmetica)].contains(&(familia, c.familia));
            if opuestas && !cantidad {
                v = v.saturating_add(self.mezcla);
            }
        }
        Coste { v, familia }
    }
}
