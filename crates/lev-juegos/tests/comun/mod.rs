//! Ayudas de las pruebas de cada motor.
#![allow(dead_code)]
use lev_juegos::{Extraido, Informe, Memoria, detectar, extraer};

/// Imagen de un píxel, hecha para estas pruebas.
pub const PNG: &[u8] = &[137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0, 58, 126, 155, 85, 0, 0, 0, 10, 73, 68, 65, 84, 120, 156, 99, 104, 0, 0, 0, 130, 0, 129, 119, 205, 114, 182, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130];
pub fn abre(v: Vec<(String, Vec<u8>)>) -> (Vec<Extraido>, Informe) {
    let mut s = vec![];
    let i = extraer(&Memoria::nueva(v), &mut |x| s.push(x));
    (s, i)
}
pub fn dato<'a>(v: &'a [Extraido], r: &str) -> &'a [u8] {
    &v.iter().find(|x| x.ruta == r).unwrap_or_else(|| panic!("falta {r}: {:?}", v.iter().map(|x| &x.ruta).collect::<Vec<_>>())).datos
}
pub fn texto(v: &[Extraido], r: &str) -> String {
    String::from_utf8(dato(v, r).to_vec()).unwrap()
}
pub fn dice(i: &Informe, t: &str) -> bool {
    i.notas.iter().any(|n| n.contains(t))
}
pub fn zlib(d: &[u8]) -> Vec<u8> {
    use std::io::Write;
    let mut z = flate2::write::ZlibEncoder::new(vec![], Default::default());
    z.write_all(d).unwrap();
    z.finish().unwrap()
}
/// Altera cada archivo al azar y lo abre: ni pánicos, ni cuelgues, ni rutas que salgan de su carpeta.
pub fn machaca(v: &[(&str, Vec<u8>)], veces: usize) {
    v.iter().for_each(|(n, b)| machaca_con(n, b, &[], veces));
}
pub fn machaca_con(nombre: &str, b: &[u8], otros: &[(String, Vec<u8>)], veces: usize) {
    use std::sync::{Mutex, Once};
    // Los pánicos capturados dentro del crate también cuentan.
    static PANICOS: Mutex<Vec<String>> = Mutex::new(vec![]);
    static UNA: Once = Once::new();
    UNA.call_once(|| {
        let antes = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |i| {
            if !i.location().is_some_and(|l| l.file().starts_with("tests")) {
                PANICOS.lock().unwrap().push(i.to_string());
            }
            antes(i);
        }));
    });
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut n = |t: usize| {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        (s % t.max(1) as u64) as usize
    };
    for _ in 0..veces {
        let mut v = b.to_vec();
        if n(5) == 0 {
            v.truncate(n(v.len() + 1));
        }
        for _ in 0..1 + n(6) {
            let z = if n(2) == 0 { v.len().min(400) } else { v.len() };
            if z < 4 {
                break;
            }
            let i = n(z - 3);
            match n(5) {
                0 => v[i] = n(256) as u8,
                1 => v[i..i + 4].fill(255),
                2 => v[i..i + 4].fill(0),
                3 => v[i] = v[i].wrapping_add(1),
                _ => v[i] ^= 1 << n(8),
            }
        }
        let t = std::time::Instant::now();
        let a = Memoria::nueva(otros.iter().cloned().chain([(nombre.to_string(), v)]));
        detectar(&a);
        let mut total = 0;
        extraer(&a, &mut |x| {
            total += x.datos.len();
            assert!(!x.ruta.starts_with('/') && !x.ruta.split('/').any(|c| c == ".." || c == "." || c.is_empty()), "ruta insegura: {}", x.ruta);
        });
        assert!(t.elapsed().as_secs() < 10, "{nombre} tarda demasiado");
        assert!(total < 256 << 20, "{nombre} da {total} bytes");
    }
    let p = PANICOS.lock().unwrap().clone();
    assert!(p.is_empty(), "{p:?}");
}
