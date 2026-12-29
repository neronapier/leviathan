//! Piezas de juegos de Cocos2d-x hechas a mano para las pruebas.
#![allow(dead_code)]
/// `print("hola")` compilado para Lua 5.1 de 32 bits.
pub fn lua() -> Vec<u8> {
    let mut o = b"\x1bLua\x51\0\x01\x04\x04\x04\x08\0".to_vec();
    let texto = |t: &str| [&(t.len() as u32 + 1).to_le_bytes()[..], t.as_bytes(), b"\0"].concat();
    o.extend([0; 12]);
    o.extend([0, 0, 2, 2]);
    let codigo = [5u32, 1 | 1 << 6 | 1 << 14, 28 | 1 << 14 | 2 << 23, 30 | 1 << 23];
    o.extend(4u32.to_le_bytes());
    codigo.iter().for_each(|c| o.extend(c.to_le_bytes()));
    o.extend(2u32.to_le_bytes());
    for t in ["print", "hola"] {
        o.push(4);
        o.extend(texto(t));
    }
    o.extend([0; 16]);
    o
}
pub const AJUSTES: &[u8] = b"window._CCSettings = { platform: \"web-mobile\", launchScene: \"db://assets/Inicio.fire\" };\n";
