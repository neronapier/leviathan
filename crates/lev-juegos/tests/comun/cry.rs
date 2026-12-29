//! Archivos de CryEngine hechos a mano para las pruebas.
#![allow(dead_code)]
fn crc(b: &[u8]) -> u32 {
    !b.iter().fold(!0u32, |c, x| (0..8).fold(c ^ *x as u32, |c, _| if c & 1 != 0 { c >> 1 ^ 0xedb8_8320 } else { c >> 1 }))
}
/// ZIP sin comprimir; el último valor es el método que declara cada archivo.
pub fn pak(v: &[(&str, &[u8], u16)]) -> Vec<u8> {
    let (mut o, mut dir) = (vec![], vec![]);
    for (n, d, m) in v {
        let mut c = vec![20, 0, 0, 0];
        c.extend(m.to_le_bytes());
        c.extend([0; 4]);
        for x in [crc(d), d.len() as u32, d.len() as u32, n.len() as u32] { c.extend(x.to_le_bytes()) }
        dir.extend([&b"PK\x01\x02\x14\0"[..], &c, &[0; 10], &(o.len() as u32).to_le_bytes(), n.as_bytes()].concat());
        o.extend([&b"PK\x03\x04"[..], &c, n.as_bytes(), d].concat());
    }
    let (i, n) = (o.len() as u32, (v.len() as u16).to_le_bytes());
    o.extend(&dir);
    o.extend([&b"PK\x05\x06\0\0\0\0"[..], &n, &n, &(dir.len() as u32).to_le_bytes(), &i.to_le_bytes(), &[0, 0]].concat());
    o
}
/// `<Luz Color="1 &lt; 2"><Nota>hola</Nota><Fin/></Luz>` en binario.
pub fn xml() -> Vec<u8> {
    let letras = b"\0Luz\0Color\x001 < 2\0Nota\0hola\0Fin\0";
    let en = |t: &[u8]| letras.windows(t.len() + 2).position(|w| w[0] == 0 && w[1..=t.len()] == *t && w[t.len() + 1] == 0).unwrap() as u32 + 1;
    let nodo = |n: &[u8], c: u32, atr: u16, hijos: u16| [&en(n).to_le_bytes()[..], &c.to_le_bytes(), &atr.to_le_bytes(), &hijos.to_le_bytes(), &[0; 16]].concat();
    let nodos = [nodo(b"Luz", 0, 1, 2), nodo(b"Nota", en(b"hola"), 0, 0), nodo(b"Fin", 0, 0, 0)].concat();
    let atributos = [en(b"Color").to_le_bytes(), en(b"1 < 2").to_le_bytes()].concat();
    let hijos = [1u32.to_le_bytes(), 2u32.to_le_bytes()].concat();
    let (pn, pa) = (44, 44 + nodos.len());
    let ph = pa + atributos.len();
    let pt = ph + hijos.len();
    let mut o = b"CryXmlB\0".to_vec();
    for x in [pt + letras.len(), pn, 3, pa, 1, ph, 2, pt, letras.len()] { o.extend((x as u32).to_le_bytes()) }
    [&o[..], &nodos, &atributos, &hijos, letras].concat()
}
/// Un triángulo con textura.
pub fn cgf() -> Vec<u8> {
    let real = |v: &[f32]| v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    let flujo = |t: u32, n: u32, k: u32, d: Vec<u8>| { let mut o = vec![]; for x in [0, t, n, k, 0, 0] { o.extend(x.to_le_bytes()) } o.extend(d); o };
    let mut malla = vec![];
    // Marcas, vértices, índices, partes; y los trozos 2 (posiciones), 3 (textura) y 4 (índices).
    for x in [0u32, 0, 3, 3, 1, 0, 0, 2, 0, 3, 0, 0, 4] { malla.extend(x.to_le_bytes()) }
    malla.resize(264, 0);
    let v = [
        (0x1000u16, 0x801u16, malla),
        (0x1016, 0x800, flujo(0, 3, 12, real(&[0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 2.5, 0.0]))),
        (0x1016, 0x800, flujo(2, 3, 8, real(&[0.0, 0.0, 1.0, 0.0, 0.0, 0.25]))),
        (0x1016, 0x800, flujo(5, 3, 2, vec![0, 0, 1, 0, 2, 0])),
    ];
    let mut o = b"CrChF\x07\0\0\x04\0\0\0\x10\0\0\0".to_vec();
    let mut p = 16 + 16 * v.len();
    for (i, (t, ver, d)) in v.iter().enumerate() {
        o.extend([t.to_le_bytes(), ver.to_le_bytes()].concat());
        for x in [i as u32 + 1, d.len() as u32, p as u32] { o.extend(x.to_le_bytes()) }
        p += d.len();
    }
    v.into_iter().for_each(|x| o.extend(x.2));
    o
}
/// XML hostil: `n` nodos con `hijos` hijos cada uno (los mismos) y `atr` atributos que citan un texto de `t` letras.
pub fn xml_hostil(n: u32, hijos: u16, atr: u16, t: usize) -> Vec<u8> {
    let letras = [&b"\0a\0"[..], &vec![b'x'; t], b"\0"].concat();
    let mut o = b"CryXmlB\0".to_vec();
    let (pn, pa) = (44, 44 + n as usize * 28);
    let ph = pa + atr as usize * 8;
    let pt = ph + hijos as usize * 4;
    for x in [pt + letras.len(), pn, n as usize, pa, atr as usize, ph, hijos as usize, pt, letras.len()] { o.extend((x as u32).to_le_bytes()) }
    for _ in 0..n { o.extend([&1u32.to_le_bytes()[..], &[0; 4], &atr.to_le_bytes(), &hijos.to_le_bytes(), &[0; 16]].concat()) }
    for _ in 0..atr { o.extend([1u32.to_le_bytes(), 3u32.to_le_bytes()].concat()) }
    for i in 0..hijos as u32 { o.extend((i + 1).to_le_bytes()) }
    o.extend(letras);
    o
}
pub const PROYECTO: &[u8] = b"{ \"version\": 4, \"info\": { \"name\": \"Faro\" }, \"require\": { \"engine\": \"engine-5.7\" } }";
