//! MPQ: archivos creados con StormLib a partir de contenido propio, y otros montados aquí para estropearlos.
use lev_paquetes::*;
use std::collections::BTreeMap;
use std::path::Path;

fn caja() -> BTreeMap<String, Vec<u8>> {
    let b = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/datos/mpq.tar.xz")).unwrap();
    abrir(&b).unwrap().into_iter().map(|e| (e.ruta, e.datos)).collect()
}
fn todo(b: &[u8]) -> (BTreeMap<String, Vec<u8>>, Vec<String>) {
    let a = abrir_con(b, Limites::default()).unwrap();
    (a.entradas.into_iter().map(|e| (e.ruta, e.datos)).collect(), a.avisos)
}

// ------------------------------------------------------------------ un MPQ hecho a mano

fn tabla() -> Vec<u32> {
    let mut t = vec![0; 0x500];
    let mut s = 0x10_0001u32;
    for i in 0..256 {
        for k in 0..5 {
            let mut m = || { s = (s * 125 + 3) % 0x2A_AAAB; s & 0xffff };
            t[i + k * 256] = m() << 16 | m();
        }
    }
    t
}
fn suma(t: &[u32], n: &str, tipo: usize) -> u32 {
    n.to_uppercase().bytes().fold((0x7FED_7FEDu32, 0xEEEE_EEEEu32), |(a, b), c| {
        let a = t[tipo * 256 + c as usize] ^ a.wrapping_add(b);
        (a, (c as u32).wrapping_add(a).wrapping_add(b).wrapping_add(b << 5).wrapping_add(3))
    }).0
}
fn cifra(t: &[u32], d: &mut [u8], mut k: u32) {
    let mut s = 0xEEEE_EEEEu32;
    for p in d.as_chunks_mut::<4>().0 {
        s = s.wrapping_add(t[0x400 + (k & 255) as usize]);
        let v = u32::from_le_bytes(*p);
        *p = (v ^ k.wrapping_add(s)).to_le_bytes();
        k = (!k << 21).wrapping_add(0x1111_1111) | k >> 11;
        s = v.wrapping_add(s).wrapping_add(s << 5).wrapping_add(3);
    }
}
const EXISTE: u32 = 0x8000_0000;
const CIFRADO: u32 = 0x1_0000;
/// Cada archivo: nombre, datos ya comprimidos, tamaño final y marcas. Sectores de 64 KB.
fn mpq(v: &[(&str, Vec<u8>, usize, u32)]) -> Vec<u8> {
    let t = tabla();
    let (mut cuerpo, mut bloques, mut hash) = (vec![0u8; 32], vec![], vec![0xffu8; 16 * 16]);
    for (i, (n, d, largo, m)) in v.iter().enumerate() {
        let mut d = d.clone();
        if m & CIFRADO != 0 { cifra(&t, &mut d, suma(&t, n.rsplit('\\').next().unwrap(), 3)) }
        [cuerpo.len() as u32, d.len() as u32, *largo as u32, m | EXISTE].iter().for_each(|x| bloques.extend(x.to_le_bytes()));
        cuerpo.extend(d);
        let mut s = suma(&t, n, 0) as usize % 16;
        while hash[s * 16 + 12] != 0xff { s = (s + 1) % 16 }
        for (k, x) in [suma(&t, n, 1), suma(&t, n, 2), 0, i as u32].iter().enumerate() { hash[s * 16 + k * 4..][..4].copy_from_slice(&x.to_le_bytes()) }
    }
    let (h, b) = (cuerpo.len() as u32, cuerpo.len() as u32 + 256);
    cifra(&t, &mut hash, suma(&t, "(hash table)", 3));
    cifra(&t, &mut bloques, suma(&t, "(block table)", 3));
    cuerpo.extend(hash);
    cuerpo.extend(&bloques);
    let fin = cuerpo.len() as u32;
    let mut c = b"MPQ\x1a".to_vec();
    [32, fin, 7 << 16, h, b, 16, v.len() as u32].iter().for_each(|x| c.extend(x.to_le_bytes()));
    cuerpo[..32].copy_from_slice(&c);
    cuerpo
}
fn crudo(n: &'static str, d: &[u8], m: u32) -> (&'static str, Vec<u8>, usize, u32) {
    (n, d.to_vec(), d.len(), m)
}
/// El mismo archivo dentro de un mapa: 512 octetos delante.
fn en_mapa(b: &[u8]) -> Vec<u8> {
    let mut v = b"HM3W\0\0\0\0Mapa de prueba\0".to_vec();
    v.resize(512, 0);
    v.extend(b);
    v
}

#[test]
fn versiones_y_compresiones() {
    let c = caja();
    for (v, n) in [("v0", 17), ("v2", 20), ("v3", 20)] {
        let comprueba = |b: &[u8]| {
            assert_eq!(reconocer(b), Some("MPQ"));
            let (m, avisos) = todo(b);
            assert!(avisos.is_empty(), "{v}: {avisos:?}");
            assert_eq!(m.len(), n, "{v}: {:?}", m.keys());
            for (r, d) in &m {
                let esperado = match &r[..] {
                    "(listfile)" | "(attributes)" => continue,
                    r if r.ends_with(".txt") => "texto.txt",
                    r if r.ends_with(".dat") => "ceros.dat",
                    // El sonido pierde calidad: se compara con lo que lee StormLib.
                    r => &format!("ref_{r}"),
                };
                assert!(*d == c[esperado], "{v}/{r}");
            }
            for r in ["carpeta/movida.txt", "carpeta/bzip2.txt", "clave.txt", "crudo.dat", "entero.txt"] { assert!(m.contains_key(r), "{v}/{r}") }
        };
        let mut b = c[&format!("{v}.mpq")].clone();
        comprueba(&b);
        // Sin las tablas clásicas, las nuevas han de bastar.
        if v != "v0" {
            b[24..32].fill(0);
            comprueba(&b);
        }
    }
}
#[test]
fn huffman_de_cada_clase() {
    let c = caja();
    for k in 0..9 {
        let d = &c[["ceros.dat", "ceros.dat", "texto.txt", "texto.txt", "pasos.dat"][k.min(4)]][..3000];
        let uno = [&[1u8][..], &c[&format!("huff{k}.bin")]].concat();
        // De una pieza y comprimido.
        let m = todo(&mpq(&[("(listfile)", b"a.x".to_vec(), 3, 0), ("a.x", uno, 3000, 0x100_0200)])).0;
        assert!(m["a.x"] == d, "clase {k}");
    }
}
#[test]
fn nombres_que_salen_del_contenido() {
    let blp = b"BLP1 una imagen de mentira".to_vec();
    let v = [
        crudo("war3map.j", b"call Pon(\"war3mapImported\\\\Torre.mdl\")\r\ncall Icono(\"Iconos\\\\BTNTorre.blp\")", CIFRADO),
        crudo("war3mapImported\\Torre.mdx", b"MDLXTEXS\0\0Texturas\\piedra.blp\0\0", CIFRADO),
        crudo("Texturas\\piedra.blp", &blp, CIFRADO),
        crudo("ReplaceableTextures\\CommandButtonsDisabled\\DISBTNTorre.blp", &blp, CIFRADO),
        crudo("secreto.blp", &blp, CIFRADO),
        crudo("suelto.blp", &blp, 0),
    ];
    let b = en_mapa(&mpq(&v));
    assert_eq!(reconocer(&b), Some("Mapa de Warcraft III"));
    let (m, a) = todo(&b);
    let n: Vec<&str> = m.keys().map(|k| &**k).collect();
    assert_eq!(n, ["ReplaceableTextures/CommandButtonsDisabled/DISBTNTorre.blp", "Texturas/piedra.blp", "file00000005.blp", "war3map.j", "war3mapImported/Torre.mdx"]);
    assert_eq!((&m["Texturas/piedra.blp"], &m["file00000005.blp"]), (&blp, &blp));
    assert_eq!(a, ["1 archivos cifrados sin abrir: su clave sale de su nombre, que no consta aquí; LEVIATHAN_NOMBRES puede dar un archivo con la lista de nombres, uno por línea"]);
}
#[test]
fn estropeado_a_proposito() {
    let mut b = mpq(&[crudo("(listfile)", b"uno.txt\r\ndos.txt", 0), crudo("uno.txt", b"primero", 0), crudo("dos.txt", b"segundo", 0)]);
    // La tabla de archivos dice tener muchos más, y uno está fuera.
    let largo = b.len();
    b[28..32].copy_from_slice(&5000u32.to_le_bytes());
    let (m, a) = todo(&en_mapa(&b));
    assert_eq!((m["uno.txt"].as_slice(), m["dos.txt"].as_slice()), (&b"primero"[..], &b"segundo"[..]));
    assert!(a[0].contains("la tabla de archivos dice tener 5000 entradas y el archivo se acaba en la 3"), "{a:?}");
    b[28..32].copy_from_slice(&3u32.to_le_bytes());
    // En un mapa, el tamaño de cabecera y la versión falsos no estorban; tampoco una cabecera falsa delante.
    b[4..8].copy_from_slice(&0x7000_0000u32.to_le_bytes());
    b[12..14].copy_from_slice(&99u16.to_le_bytes());
    assert_eq!(todo(&en_mapa(&b)).0.len(), 3);
    let falsa = [&b"MPQ\x1a"[..], &[0x20; 508]].concat();
    assert_eq!(todo(&en_mapa(&[&falsa[..], &b].concat())).0.len(), 3);
    // Un archivo cuyo contenido está fuera se nombra y no impide leer los demás.
    let mut c = mpq(&[crudo("(listfile)", b"uno.txt\r\ndos.txt", 0), ("uno.txt", vec![1; 9], 1 << 20, 0x200), crudo("dos.txt", b"segundo", 0)]);
    let (m, a) = todo(&c);
    assert_eq!(m.len(), 2);
    assert!(a.iter().any(|x| x.starts_with("uno.txt: ")), "{a:?}");
    c.truncate(200);
    assert!(abrir_con(&c, Limites::default()).is_err());
    assert!(abrir_con(&b[..largo], Limites { bytes: 10, entradas: 9 }).is_err());
}
#[test]
fn registros_ajenos() {
    let mut b = mpq(&[crudo("(listfile)", b"uno.txt", 0), crudo("uno.txt", b"primero", 0)]);
    for n in [40u32, 300] {
        b.extend(b"W3XG\r\n\x1a\n\x02\0\x68\0\x0d\0\0\0");
        b.extend(n.to_le_bytes());
        b.extend(vec![0xA5; n as usize + 210]);
    }
    let (m, a) = todo(&b);
    assert_eq!(m.len(), 2);
    assert_eq!(a, ["2 registros W3XG, 800 bytes: contenido cifrado por un cargador ajeno al formato MPQ, que ninguna tabla nombra; no se abre"]);
}
#[test]
fn danado_sin_panic() {
    let c = caja();
    let lim = Limites { bytes: 4 << 20, entradas: 200 };
    let mut s = 7u32;
    let mut azar = || { s ^= s << 13; s ^= s >> 17; s ^= s << 5; s as usize };
    let mano = mpq(&[crudo("(listfile)", b"uno.txt\r\ndos.txt", 0), crudo("uno.txt", b"primero", CIFRADO), crudo("dos.txt", b"segundo", 0)]);
    for b in [&c["v0.mpq"], &c["v2.mpq"], &c["v3.mpq"], &mano] {
        for i in 0..250 {
            let mut d = b.clone();
            // La mitad de las veces, en la cabecera.
            for _ in 0..1 + azar() % 6 {
                let k = azar() % if i % 2 == 0 { 208.min(d.len()) } else { d.len() };
                d[k] = azar() as u8;
            }
            if i % 5 == 0 { d.truncate(azar() % b.len()) }
            let _ = abrir_con(&d, lim);
        }
    }
    // Cada descompresor, con los datos rotos.
    for k in 0..9 {
        for m in [1u8, 2, 8, 0x10, 0x12, 0x20, 0x40, 0x80, 0xff] {
            let mut d = [&[m][..], &c[&format!("huff{k}.bin")]].concat();
            for _ in 0..30 {
                let i = 1 + azar() % (d.len() - 1);
                d[i] = azar() as u8;
                let _ = abrir_con(&mpq(&[("a.x", d.clone(), 60_000, 0x100_0200)]), lim);
            }
        }
    }
}
