//! Lo que los juegos cifran, con la clave que da el usuario. Los .pak son de UnrealPak, con la clave de prueba que publica
//! repak; lo demás se cifra aquí con openssl o con otra implementación.
use lev_juegos::{ConClave, Extraido, Informe, Memoria, extraer};
use lev_paquetes::{Clave, Pega};
use std::io::Write;
use std::process::{Command, Stdio};
#[path = "comun/ue.rs"]
#[allow(dead_code)]
mod ue;

const PAK: &[u8] = include_bytes!("datos/pack_v11_encrypt.pak");
const PAK_INDICE: &[u8] = include_bytes!("datos/pack_v11_encryptindex.pak");
/// La de las pruebas de repak (repak/tests/test.rs).
const DE_REPAK: &str = "lNJbw660IOC+kU7cnVQ1oeqrXyhk4J6UAZrCBbcnp94=";
const NUESTRA: &str = "0x00112233445566778899aabbccddeeff102132435465768798a9babbdcdddeef";
const OTRA: &str = "ff112233445566778899aabbccddeeff102132435465768798a9babbdcdddeef";

fn abre(v: &[(&str, Vec<u8>)], clave: Option<&str>) -> (Vec<Extraido>, Informe) {
    let mut s = vec![];
    let m = Memoria::nueva(v.iter().map(|(n, d)| (n.to_string(), d.clone())));
    let i = extraer(&ConClave(&m, clave.and_then(|c| Clave::nueva(c.into()))), &mut |x| s.push(x));
    for c in [DE_REPAK, NUESTRA, OTRA].map(|c| c.trim_start_matches("0x")) {
        assert!(!i.notas.iter().any(|n| n.contains(c)), "la clave sale en los avisos: {:?}", i.notas);
        assert!(!s.iter().any(|x| x.datos.windows(c.len()).any(|w| w == c.as_bytes())));
    }
    (s, i)
}
fn dato<'a>(v: &'a [Extraido], r: &str) -> &'a [u8] {
    &v.iter().find(|x| x.ruta == r).unwrap_or_else(|| panic!("falta {r}: {:?}", v.iter().map(|x| &x.ruta).collect::<Vec<_>>())).datos
}
fn dice(i: &Informe, t: &str) -> bool { i.notas.iter().any(|n| n.contains(t)) }
fn openssl(args: &[&str], d: &[u8]) -> Vec<u8> {
    let mut p = Command::new("openssl").args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("hace falta openssl");
    let mut e = p.stdin.take().unwrap();
    let d = d.to_vec();
    let h = std::thread::spawn(move || e.write_all(&d));
    let o = p.wait_with_output().unwrap();
    h.join().unwrap().unwrap();
    assert!(o.status.success());
    o.stdout
}
fn relleno(d: &[u8]) -> Vec<u8> { let mut d = d.to_vec(); d.resize(d.len().next_multiple_of(16), 0); d }
fn ecb(d: &[u8]) -> Vec<u8> { openssl(&["enc", "-aes-256-ecb", "-nopad", "-K", &NUESTRA[2..]], &relleno(d)) }

#[test]
fn paquetes_de_unreal() {
    for pak in [PAK, PAK_INDICE] {
        let v = [("j.pak", pak.to_vec())];
        let (s, i) = abre(&v, Some(DE_REPAK));
        assert_eq!(dato(&s, "j.pak/mount/point/root/test.txt"), include_bytes!("datos/pak_test.txt"));
        assert_eq!(dato(&s, "j.pak/mount/point/root/zeros.bin"), [0; 2048]);
        assert_eq!((s.len(), &i.notas[..], i.clave), (5, &[][..], None));
        let (s, i) = abre(&v, None);
        assert!(s.len() < 2 && i.clave == Some(Pega::Falta) && dice(&i, "hace falta su clave"), "{i:?}");
        let (s, i) = abre(&v, Some("no es una clave AES"));
        assert!(s.len() < 2 && i.clave == Some(Pega::NoEs) && dice(&i, "64 cifras hexadecimales"), "{i:?}");
    }
    // El índice permite saber que la clave no es esa, y también que está dañado.
    let (s, i) = abre(&[("j.pak", PAK_INDICE.to_vec())], Some(OTRA));
    assert!(s.is_empty() && i.clave == Some(Pega::NoEs) && dice(&i, "la clave no es esa"), "{i:?}");
    let mut b = PAK_INDICE.to_vec();
    let n = b.len();
    let pie = b.windows(4).rposition(|w| w == [0xe1, 0x12, 0x6f, 0x5a]).unwrap();
    let ini = u64::from_le_bytes(b[pie + 8..pie + 16].try_into().unwrap()) as usize;
    b[ini + 70] ^= 1;
    assert!(ini + 70 < n);
    let (_, i) = abre(&[("j.pak", b)], Some(DE_REPAK));
    assert!(i.clave.is_none() && dice(&i, "dañado"), "{i:?}");
    // Sin cifrar el índice, solo si algo de dentro lo permite: aquí hay una imagen PNG.
    let (_, i) = abre(&[("j.pak", PAK.to_vec())], Some(OTRA));
    assert!(dice(&i, "sin poder comprobar") || i.clave == Some(Pega::NoSeSabe), "{i:?}");
}
#[test]
fn contenedores_de_unreal() {
    // Los bloques ya van alineados a 16: se cifran los datos y la lista de nombres.
    let (mut t, c) = ue::iostore(&[(2, "Mapas/uno.ubulk", b"datos sueltos del mapa uno", None), (2, "dos.ubulk", b"0123456789abcdef", None)], 2);
    // Bloques y nombres empiezan detrás de la cabecera, las tablas y el método.
    let ini = 144 + 2 * (12 + 10 + 12) + 32;
    let dir = ecb(&t[ini..]);
    t[48..52].copy_from_slice(&(dir.len() as u32).to_le_bytes());
    t.truncate(ini);
    t.extend(dir);
    let v = [("j.utoc", t.clone()), ("j.ucas", ecb(&c))];
    let (s, i) = abre(&v, Some(NUESTRA));
    assert_eq!(dato(&s, "j.utoc/dos.ubulk"), b"0123456789abcdef");
    assert!(s.iter().any(|x| x.datos == b"datos sueltos del mapa uno") && i.clave.is_none(), "{i:?}");
    let (s, i) = abre(&v, Some(OTRA));
    assert!(s.is_empty() && i.clave == Some(Pega::NoEs), "{i:?}");
    let (s, i) = abre(&v, None);
    assert!(s.is_empty() && i.clave == Some(Pega::Falta), "{i:?}");
}

fn md5(d: &[u8]) -> Vec<u8> { openssl(&["dgst", "-md5", "-binary"], d) }
const IV: [u8; 16] = *b"vector de inicio";
/// Como `FileAccessEncrypted` de Godot 4, sin marca.
fn godot4(d: &[u8]) -> Vec<u8> {
    let iv: String = IV.iter().map(|x| format!("{x:02x}")).collect();
    [&md5(d)[..], &(d.len() as u64).to_le_bytes(), &IV, &openssl(&["enc", "-aes-256-cfb", "-K", &NUESTRA[2..], "-iv", &iv], &relleno(d))].concat()
}
/// Un paquete de Godot con los archivos ya cifrados, y su índice cifrado o no.
fn pck(formato: u32, archivos: &[(&str, Vec<u8>, usize, bool)], indice: bool) -> Vec<u8> {
    let mut dir = vec![];
    let mut pos = 0u64;
    for (n, d, largo, cifrado) in archivos {
        dir.extend((n.len() as u32).to_le_bytes());
        dir.extend(n.as_bytes());
        dir.extend(pos.to_le_bytes());
        dir.extend((*largo as u64).to_le_bytes());
        dir.extend([0; 16]);
        if formato > 1 { dir.extend((*cifrado as u32).to_le_bytes()) }
        pos += d.len() as u64;
    }
    if indice { dir = godot4(&dir) }
    let cab = if formato == 1 { 84 } else { 96 };
    let base = (cab + 4 + dir.len()) as u64;
    if formato == 1 {
        // Las posiciones del formato 1 cuentan desde el principio del archivo.
        let mut i = 0;
        for (n, ..) in archivos {
            let p = i + 4 + n.len();
            let x = u64::from_le_bytes(dir[p..p + 8].try_into().unwrap()) + base;
            dir[p..p + 8].copy_from_slice(&x.to_le_bytes());
            i = p + 32;
        }
    }
    let mut b = b"GDPC".to_vec();
    for x in [formato, if formato == 1 { 3 } else { 4 }, 2, 1] { b.extend(x.to_le_bytes()) }
    if formato > 1 { b.extend((indice as u32).to_le_bytes()); b.extend(base.to_le_bytes()) }
    b.resize(cab, 0);
    b.extend((archivos.len() as u32).to_le_bytes());
    b.extend(dir);
    for x in archivos { b.extend(&x.1) }
    b
}
#[test]
fn godot() {
    let gdc = include_bytes!("datos/pixelorama0.gdc");
    for indice in [false, true] {
        let archivos = [("res://b.gdc", godot4(gdc), gdc.len(), true), ("res://nota.txt", godot4(b"hola"), 4, true), ("res://libre.txt", b"libre".to_vec(), 5, false)];
        let v = [("j.pck", pck(2, &archivos, indice))];
        let (s, i) = abre(&v, Some(NUESTRA));
        assert_eq!((dato(&s, "j.pck/nota.txt"), dato(&s, "j.pck/libre.txt")), (&b"hola"[..], &b"libre"[..]));
        assert!(!dato(&s, "j.pck/b.gd").is_empty());
        assert_eq!((&i.notas[..], i.clave), (&[][..], None));
        let (s, i) = abre(&v, None);
        assert!(s.len() == !indice as usize && i.clave == Some(Pega::Falta), "{i:?}");
        let (s, i) = abre(&v, Some(OTRA));
        assert!(s.len() == !indice as usize && i.clave == Some(Pega::NoSeSabe), "{i:?}");
        // Un archivo dañado, con la clave comprobada en los demás.
        let mut b = v[0].1.clone();
        let p = b.len() - 5 - 16;
        b[p] ^= 1;
        let (s, i) = abre(&[("j.pck", b)], Some(NUESTRA));
        assert!(i.clave.is_none() && dice(&i, "nota.txt: está dañado") && !s.iter().any(|x| x.ruta.contains("nota")), "{i:?}");
    }
}
#[test]
fn guiones_cifrados_de_godot_3() {
    let gdc = include_bytes!("datos/rota.gdc");
    let gde = [&b"GDEC\x01\0\0\0"[..], &md5(gdc), &(gdc.len() as u64).to_le_bytes(), &ecb(gdc)].concat();
    let v = [("j.pck", pck(1, &[("res://b.gde", gde.clone(), gde.len(), false)], false))];
    let (s, i) = abre(&v, Some(NUESTRA));
    assert!(!dato(&s, "j.pck/b.gd").is_empty() && i.notas.is_empty(), "{i:?}");
    assert_eq!(abre(&v, None).1.clave, Some(Pega::Falta));
    assert_eq!(abre(&v, Some(OTRA)).1.clave, Some(Pega::NoSeSabe));
}
#[test]
fn guiones_de_cocos() {
    let (lua, js) = ("-- hecho aquí\nlocal vidas = 3\nprint(vidas)\n".repeat(20), "var vidas = 3;\nconsole.log(vidas);\n".repeat(20));
    let k = "clave-de-prueba";
    let mut z = flate2::write::GzEncoder::new(vec![], flate2::Compression::default());
    z.write_all(js.as_bytes()).unwrap();
    // La otra implementación solo cifra texto: el comprimido, con sus bytes en bruto y el largo puesto a mano.
    let z = z.finish().unwrap();
    let mut crudo = z.clone();
    crudo.resize(z.len().next_multiple_of(4), 0);
    crudo.extend((z.len() as u32).to_le_bytes());
    let v = [
        ("assets/src/a.luac", [b"MARCA", &xxtea::encrypt(&lua, k)[..]].concat()),
        ("assets/src/b.jsc", xxtea::encrypt_raw(&crudo, k)),
        ("assets/src/main.lua", b"print(1)\n".to_vec()),
        ("lib/libcocos2dlua.so", b"\x7fELF".to_vec()),
        ("assets/a.pvr.ccz", b"CCZ!\0\0\0\x01\0\0\0\0\0\0\0\x10....".to_vec()),
    ];
    let (s, i) = abre(&v, Some(k));
    assert_eq!(dato(&s, "assets/src/a.luac"), lua.as_bytes(), "{i:?}");
    assert!(String::from_utf8_lossy(dato(&s, "assets/src/b.js")).contains("console.log(vidas)"), "{i:?}");
    assert_eq!(i.clave, None, "{i:?}");
    let (_, i) = abre(&v, None);
    assert!(i.clave == Some(Pega::Falta) && dice(&i, "«MARCA"), "{i:?}");
    let (_, i) = abre(&v, Some("otra"));
    assert_eq!(i.clave, Some(Pega::NoSeSabe), "{i:?}");
}

#[test]
fn danados_con_clave() {
    let gdc = include_bytes!("datos/pixelorama0.gdc");
    let casos = [
        ("j.pak", PAK.to_vec(), DE_REPAK),
        ("j.pak", PAK_INDICE.to_vec(), DE_REPAK),
        ("j.pck", pck(2, &[("res://b.gdc", godot4(gdc), gdc.len(), true)], true), NUESTRA),
        ("j.pck", pck(2, &[("res://b.gdc", godot4(gdc), gdc.len(), true)], false), NUESTRA),
    ];
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut n = |t: usize| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s % t as u64) as usize };
    for (r, b, k) in casos {
        for _ in 0..200 {
            let mut v = b.clone();
            if n(4) == 0 { v.truncate(n(b.len()) + 8) }
            for _ in 0..1 + n(4) {
                // La mitad, cerca del principio o del final, que es donde están los índices.
                let z = v.len() - 4;
                let i = match n(4) { 0 => n(z.min(300)), 1 => z - n(z.min(300)), _ => n(z) };
                if n(2) == 0 { v[i] ^= 1 << n(8) } else { v[i..i + 4].fill([0, 255][n(2)]) }
            }
            let t = std::time::Instant::now();
            abre(&[(r, v)], Some(k));
            assert!(t.elapsed().as_secs() < 5, "{r} tarda demasiado");
        }
    }
}
