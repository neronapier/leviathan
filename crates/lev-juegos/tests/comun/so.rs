//! Archivos de Source hechos a mano para las pruebas.
#![allow(dead_code)]
pub fn crc(b: &[u8]) -> u32 {
    !b.iter().fold(!0u32, |c, x| (0..8).fold(c ^ *x as u32, |c, _| if c & 1 != 0 { c >> 1 ^ 0xedb8_8320 } else { c >> 1 }))
}
/// VPK con los datos dentro. Cada archivo: extensión, carpeta, nombre y contenido; `previo` bytes van en el índice.
pub fn vpk(version: u32, v: &[(&str, &str, &str, &[u8])], previo: usize) -> Vec<u8> {
    let (mut t, mut d) = (vec![], vec![]);
    for (e, c, n, b) in v {
        for x in [e, c, n] { t.extend([x.as_bytes(), b"\0"].concat()) }
        let k = previo.min(b.len());
        t.extend(crc(b).to_le_bytes());
        t.extend((k as u16).to_le_bytes());
        t.extend(0x7fffu16.to_le_bytes());
        t.extend((d.len() as u32).to_le_bytes());
        t.extend(((b.len() - k) as u32).to_le_bytes());
        t.extend([0xff, 0xff]);
        t.extend(&b[..k]);
        t.extend([0, 0]);
        d.extend(&b[k..]);
    }
    t.push(0);
    let mut o = vec![];
    for x in [0x55aa_1234, version, t.len() as u32] { o.extend(x.to_le_bytes()) }
    if version == 2 {
        for x in [d.len() as u32, 0, 48, 0] { o.extend(x.to_le_bytes()) }
    }
    [o, t, d].concat()
}
pub const FICHA: &[u8] = b"\"GameInfo\"\n{\n\tgame \"Faro\"\n\tFileSystem\n\t{\n\t\tSearchPaths { game |gameinfo_path|. }\n\t}\n}\n";
/// Mapa con sus entidades y un ZIP dentro.
pub fn mapa(entidades: &[u8], zip: &[u8]) -> Vec<u8> {
    let mut o = b"VBSP\x14\0\0\0".to_vec();
    o.resize(1036, 0);
    for (i, d) in [(0, entidades), (40, zip)] {
        let e = 8 + i * 16;
        let p = o.len() as u32;
        o[e..e + 4].copy_from_slice(&p.to_le_bytes());
        o[e + 4..e + 8].copy_from_slice(&(d.len() as u32).to_le_bytes());
        o.extend(d);
    }
    o
}
/// Textura de 2×2 en BGR con dos niveles y dos fotogramas.
pub fn vtf(menor: u32) -> Vec<u8> {
    let cab: u32 = if menor >= 3 { 88 } else { 80 };
    let mut o = b"VTF\0\x07\0\0\0".to_vec();
    for x in [menor, cab] { o.extend(x.to_le_bytes()) }
    for x in [2u16, 2, 0, 0, 2, 0] { o.extend(x.to_le_bytes()) }
    o.resize(52, 0);
    o.extend(3u32.to_le_bytes());
    o.push(2);
    o.extend(u32::MAX.to_le_bytes());
    o.extend([0, 0, 1, 0]);
    if menor >= 3 {
        o.resize(68, 0);
        o.push(1);
        o.resize(80, 0);
        o.extend([0x30, 0, 0, 0]);
        o.extend(cab.to_le_bytes());
    }
    o.resize(cab as usize, 0);
    // Los dos fotogramas del nivel pequeño y los dos del grande.
    o.extend([9; 6]);
    (0..8u8).for_each(|i| o.extend([200, 100, i]));
    o
}
