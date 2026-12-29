//! Lo cifrado, con archivos hechos aquí con 7z y openssl: se abre con su clave, y se dice qué pasa con otra o con daños.
use lev_paquetes::{Abierto, Clave, Fallo, Limites, Pega, abrir_con_clave, clave};
use std::path::Path;
use std::process::{Command, Stdio};

const BUENA: &str = "contraseña ñandú 42";
/// En un ZIP no está definido cómo se escriben las tildes, y 7z no las admite.
const ZIP: &str = "una de prueba 42";
fn haz(d: &Path, orden: &str, args: &[&str]) {
    let o = Command::new(orden).current_dir(d).args(args).stdin(Stdio::null()).output().unwrap_or_else(|e| panic!("hace falta {orden}: {e}"));
    assert!(o.status.success(), "{orden} {args:?}: {} {}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
}
fn carpeta() -> tempfile::TempDir {
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    std::fs::write(d.path().join("uno.txt"), "Una nota cualquiera.\n".repeat(3000)).unwrap();
    std::fs::write(d.path().join("dos.bin"), (0..40_000u32).flat_map(|i| (i.wrapping_mul(2_654_435_761)).to_le_bytes()).collect::<Vec<u8>>()).unwrap();
    d
}
fn con(b: &[u8], c: Option<&str>) -> Result<Abierto, Fallo> { abrir_con_clave(b, Limites::default(), c.and_then(|c| Clave::nueva(c.into())).as_ref()) }
fn pega(b: &[u8], c: Option<&str>) -> Option<Pega> {
    let e = con(b, c).expect_err("no tenía que abrirse");
    for c in [BUENA, ZIP, "otra clave"] { assert!(!e.texto.contains(c), "{e}") }
    e.clave
}
fn esta_todo(d: &Path, a: &Abierto) {
    for n in ["uno.txt", "dos.bin"] {
        let e = a.entradas.iter().find(|e| e.ruta == n).unwrap_or_else(|| panic!("falta {n}: {:?}", a.avisos));
        assert!(e.datos == std::fs::read(d.join(n)).unwrap(), "{n}");
    }
    assert_eq!((a.clave, &a.avisos[..]), (None, &[][..]));
}

#[test]
fn zip_con_los_dos_cifrados() {
    let t = carpeta();
    let d = t.path();
    let p = format!("-p{ZIP}");
    for (n, m) in [("AES256", "Deflate"), ("AES192", "LZMA"), ("AES128", "Copy"), ("ZipCrypto", "Deflate"), ("ZipCrypto", "Deflate64"), ("AES256", "BZip2"), ("ZipCrypto", "PPMd")] {
        let a = format!("{n}{m}.zip");
        haz(d, "7z", &["a", "-tzip", &format!("-mem={n}"), &format!("-mm={m}"), &p, &a, "uno.txt", "dos.bin"]);
        let b = std::fs::read(d.join(&a)).unwrap();
        esta_todo(d, &con(&b, Some(ZIP)).unwrap_or_else(|e| panic!("{a}: {e}")));
        assert_eq!(pega(&b, None), Some(Pega::Falta), "{a}");
        // ZipCrypto deja pasar una de cada 256 claves malas; esta la rechazan los dos.
        let mala = pega(&b, Some("otra clave"));
        assert!(mala == Some(Pega::NoEs) || n == "ZipCrypto" && mala == Some(Pega::NoSeSabe), "{a}: {mala:?}");
    }
    // Dañado con la clave buena no es «la clave no es esa».
    let mut b = std::fs::read(d.join("AES128Copy.zip")).unwrap();
    b[5000] ^= 1;
    let a = con(&b, Some(ZIP)).unwrap();
    assert!(a.entradas.len() == 1 && a.clave.is_none() && a.avisos[0].contains("está dañado"), "{:?}", a.avisos);
    // Con solo una parte cifrada, el resto sale igual y se dice qué falta.
    haz(d, "7z", &["a", "-tzip", "mixto.zip", "uno.txt"]);
    haz(d, "7z", &["a", "-tzip", "-mem=AES256", &p, "mixto.zip", "dos.bin"]);
    let b = std::fs::read(d.join("mixto.zip")).unwrap();
    let a = con(&b, None).unwrap();
    assert!(a.entradas.len() == 1 && a.clave == Some(Pega::Falta) && a.avisos == ["dos.bin: está cifrado: hace falta su clave"], "{:?}", a.avisos);
    esta_todo(d, &con(&b, Some(ZIP)).unwrap());
}

#[test]
fn siete_zip_y_su_lista_cifrada() {
    let t = carpeta();
    let d = t.path();
    let p = format!("-p{BUENA}");
    for (a, mas) in [("a.7z", &[][..]), ("b.7z", &["-mhe=on"]), ("c.7z", &["-m0=Copy"]), ("d.7z", &["-ms=off", "-mhe=on"]), ("e.7z", &["-m0=BCJ", "-m1=LZMA2"])] {
        haz(d, "7z", &[&["a", &p], mas, &[a, "uno.txt", "dos.bin"]].concat());
        let b = std::fs::read(d.join(a)).unwrap();
        esta_todo(d, &con(&b, Some(BUENA)).unwrap_or_else(|e| panic!("{a}: {e}")));
        assert_eq!(pega(&b, None), Some(Pega::Falta), "{a}");
        assert_eq!(pega(&b, Some("otra clave")), Some(Pega::NoSeSabe), "{a}");
    }
    // Si la lista se abrió con la clave, lo que falle después está dañado.
    let mut b = std::fs::read(d.join("d.7z")).unwrap();
    b[100] ^= 1;
    let a = con(&b, Some(BUENA)).unwrap();
    assert!(a.entradas.len() == 1 && a.clave.is_none() && a.avisos[0].contains("está dañado"), "{:?}", a.avisos);
    // Una clave de más no molesta en uno sin cifrar.
    haz(d, "7z", &["a", "z.7z", "uno.txt", "dos.bin"]);
    esta_todo(d, &con(&std::fs::read(d.join("z.7z")).unwrap(), Some(BUENA)).unwrap());
}

#[test]
fn siete_zip_con_una_derivacion_enorme_no_ocupa_el_equipo() {
    let t = carpeta();
    let d = t.path();
    haz(d, "7z", &["a", &format!("-p{BUENA}"), "a.7z", "uno.txt"]);
    let mut b = std::fs::read(d.join("a.7z")).unwrap();
    // El byte tras el identificador y el largo dice las vueltas, 2 elevado a ese número.
    let i = b.windows(4).rposition(|w| w == b"\x06\xf1\x07\x01").unwrap() + 5;
    b[i] = b[i] & 0xc0 | 62;
    // Los controles del índice, rehechos: así no lo rechaza por estar dañado.
    let crc = |b: &[u8]| { let mut c = 0xffff_ffffu32; for x in b { c ^= *x as u32; for _ in 0..8 { c = c >> 1 ^ 0xedb8_8320 & (c & 1).wrapping_neg() } } !c };
    let n = |i: usize| u32::from_le_bytes(b[i..i + 4].try_into().unwrap()) as usize;
    let c = crc(&b[32 + n(12)..][..n(20)]);
    b[28..32].copy_from_slice(&c.to_le_bytes());
    let c = crc(&b[12..32]);
    b[8..12].copy_from_slice(&c.to_le_bytes());
    let t = std::time::Instant::now();
    let e = con(&b, Some(BUENA)).unwrap_err();
    assert!(e.texto.contains("2^62") && e.clave.is_none(), "{e}");
    assert!(t.elapsed().as_secs() < 5);
}

#[test]
fn openssl_enc() {
    let t = carpeta();
    let d = t.path();
    haz(d, "7z", &["a", "-tzip", "dentro.zip", "uno.txt", "dos.bin"]);
    let k = format!("pass:{BUENA}");
    let casos: [(&[&str], Option<&str>); 9] = [
        (&["-aes-256-cbc", "-pbkdf2"], None),
        (&["-aes-128-cbc"], None),
        (&["-aes-192-cbc", "-md", "md5"], None),
        (&["-aes-256-cbc", "-pbkdf2", "-a"], None),
        (&["-aes-256-cbc", "-pbkdf2", "-iter", "50000", "-md", "sha512"], Some("aes-256-cbc -pbkdf2 -iter 50000 -md sha512")),
        (&["-aes-128-ctr", "-pbkdf2"], Some("-aes-128-ctr -pbkdf2")),
        (&["-aes-256-ctr", "-md", "sha1"], Some("-aes-256-ctr -md sha1")),
        (&["-aes-192-cbc", "-md", "sha512"], Some("-aes-192-cbc -md sha512")),
        (&["-aes-256-cbc", "-pbkdf2", "-md", "md5"], Some("-aes-256-cbc -pbkdf2 -md md5")),
    ];
    for (op, dicho) in casos {
        for f in ["uno.txt", "dentro.zip"] {
            haz(d, "openssl", &[&["enc"], op, &["-pass", &k, "-in", f, "-out", "x.enc"]].concat());
            let b = std::fs::read(d.join("x.enc")).unwrap();
            let c = |t: &str| Clave::nueva(t.into()).unwrap().con_openssl(dicho.map(|o| o.parse().unwrap()));
            let a = abrir_con_clave(&b, Limites::default(), Some(&c(BUENA))).unwrap_or_else(|e| panic!("{op:?}: {e}"));
            assert!(a.entradas[0].datos == std::fs::read(d.join(f)).unwrap() && a.avisos[0].starts_with("descifrado con aes-") && !a.avisos[0].contains("puede que"), "{op:?} {:?}", a.avisos);
            assert_eq!(pega(&b, None), Some(Pega::Falta));
            // Con otra clave: o no sale nada, o se avisa de que no se ha podido comprobar.
            match abrir_con_clave(&b, Limites::default(), Some(&c("otra clave"))) {
                Ok(a) => assert!(a.avisos[0].contains("puede que la clave"), "{:?}", a.avisos),
                Err(e) => assert!(e.clave == Some(Pega::NoSeSabe) && e.texto.contains("no permite distinguirlo"), "{e}"),
            }
        }
    }
    // Cortado por la mitad de un bloque: eso sí se sabe sin la clave.
    haz(d, "openssl", &["enc", "-aes-256-cbc", "-pbkdf2", "-pass", &k, "-in", "uno.txt", "-out", "x.enc"]);
    let b = std::fs::read(d.join("x.enc")).unwrap();
    let e = con(&b[..b.len() - 5], Some(BUENA)).unwrap_err();
    assert!(e.clave.is_none() && e.texto.contains("cortado"), "{e}");
    assert!(con(&b[..16], Some(BUENA)).is_err() && con(&b[..9], Some(BUENA)).is_err());
}

/// ECB y CFB contra openssl, y XXTEA contra otra implementación.
#[test]
fn cifrados_de_los_juegos() {
    let t = carpeta();
    let d = t.path();
    let k: [u8; 32] = std::array::from_fn(|i| i as u8 * 7 + 1);
    let iv: [u8; 16] = std::array::from_fn(|i| i as u8 * 3 + 5);
    let hexa = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let claro = std::fs::read(d.join("dos.bin")).unwrap();
    haz(d, "openssl", &["enc", "-aes-256-ecb", "-nopad", "-K", &hexa(&k), "-in", "dos.bin", "-out", "ecb"]);
    let mut v = std::fs::read(d.join("ecb")).unwrap();
    clave::aes_ecb(&k, &mut v);
    assert!(v == claro);
    // Un largo que no es múltiplo de 16.
    haz(d, "openssl", &["enc", "-aes-256-cfb", "-K", &hexa(&k), "-iv", &hexa(&iv), "-in", "uno.txt", "-out", "cfb"]);
    let mut v = std::fs::read(d.join("cfb")).unwrap();
    assert!(!v.len().is_multiple_of(16));
    clave::aes_cfb(&k, &iv, &mut v);
    assert!(v == std::fs::read(d.join("uno.txt")).unwrap());
    for c in ["clave de prueba", "dieciseis letras", "k"] {
        for t in ["a", "abcd", "print('hola')\n", &"local x = 1\n".repeat(500)] {
            let e = xxtea::encrypt(t, c);
            assert_eq!(clave::xxtea(c.as_bytes(), &e).as_deref(), Some(t.as_bytes()));
            assert_ne!(clave::xxtea(b"otra", &e).as_deref(), Some(t.as_bytes()));
        }
    }
}
