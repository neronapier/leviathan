//! Archivos cifrados y sin formato hechos aquí mismo con los programas de verdad: se dice qué son, con qué están cifrados
//! y qué hace falta, sin inventar nada.
use leviathan::{ficha, firmas};
use std::path::Path;
use std::process::{Command, Stdio};

const CLAVE: &str = "una clave de prueba 42";
fn haz(d: &Path, orden: &str, args: &[&str]) {
    let o = Command::new(orden).current_dir(d).env("GNUPGHOME", d.join("gpg")).args(args).stdin(Stdio::null()).output().unwrap_or_else(|e| panic!("hace falta {orden}: {e}"));
    assert!(o.status.success(), "{orden} {args:?}: {}", String::from_utf8_lossy(&o.stderr));
}
fn carpeta() -> tempfile::TempDir {
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    std::fs::create_dir(d.path().join("gpg")).unwrap();
    #[cfg(unix)]
    std::fs::set_permissions(d.path().join("gpg"), std::os::unix::fs::PermissionsExt::from_mode(0o700)).unwrap();
    std::fs::write(d.path().join("nota.txt"), "Una nota cualquiera.\n".repeat(300)).unwrap();
    d
}

#[test]
fn lo_cifrado_dice_con_que_y_que_hace_falta() {
    let t = carpeta();
    let d = t.path();
    haz(d, "openssl", &["enc", "-aes-256-cbc", "-pbkdf2", "-pass", &format!("pass:{CLAVE}"), "-in", "nota.txt", "-out", "a.enc"]);
    let gpg = |mas: &[&str]| haz(d, "gpg", &[&["--batch", "--yes", "--no-symkey-cache", "--pinentry-mode", "loopback", "--passphrase", CLAVE], mas].concat());
    gpg(&["--cipher-algo", "AES256", "-o", "b.gpg", "-c", "nota.txt"]);
    gpg(&["--cipher-algo", "CAMELLIA128", "--armor", "-o", "c.asc", "-c", "nota.txt"]);
    gpg(&["--quick-gen-key", "Prueba Ficticia <gonzales.alberto2026@gmail.com>", "default", "default", "never"]);
    gpg(&["--trust-model", "always", "-r", "gonzales.alberto2026@gmail.com", "-o", "d.gpg", "-e", "nota.txt"]);
    gpg(&["-o", "publica.gpg", "--export"]);
    let f = ficha::analizar(&std::fs::read(d.join("publica.gpg")).unwrap());
    assert!(f.formato == "Claves de PGP" && f.proteccion.is_none(), "{f}");
    // Que no quede su agente en marcha.
    haz(d, "gpgconf", &["--kill", "all"]);
    let p = format!("-p{CLAVE}");
    haz(d, "7z", &["a", "-tzip", "-mem=AES256", &p, "e.zip", "nota.txt"]);
    haz(d, "7z", &["a", "-tzip", "-mem=ZipCrypto", &p, "f.zip", "nota.txt"]);
    haz(d, "7z", &["a", &p, "g.7z", "nota.txt"]);
    haz(d, "7z", &["a", &p, "-mhe=on", "h.7z", "nota.txt"]);
    haz(d, "7z", &["a", "i.7z", "nota.txt"]);
    haz(d, "7z", &["a", "j.zip", "nota.txt"]);
    haz(d, "ssh-keygen", &["-q", "-t", "ed25519", "-C", "prueba", "-N", CLAVE, "-f", "k"]);
    haz(d, "ssh-keygen", &["-q", "-t", "ed25519", "-C", "prueba", "-N", "", "-f", "l"]);
    for (a, formato, con, falta) in [
        ("a.enc", "Cifrado con OpenSSL (enc)", "la cabecera no dice con qué", "la contraseña, y saber con qué cifrado"),
        ("b.gpg", "Mensaje cifrado con PGP", "PGP con AES de 256 bits", "hace falta la contraseña"),
        ("c.asc", "Mensaje de PGP, en texto", "PGP con Camellia de 128 bits", "hace falta la contraseña"),
        ("d.gpg", "Mensaje cifrado con PGP", "el cifrado va dentro", "la clave privada "),
        ("e.zip", "ZIP (MSIX u otro)", "1 de 1 archivos, con AES de 256 bits", "la contraseña"),
        ("f.zip", "ZIP (MSIX u otro)", "1 de 1 archivos, con ZipCrypto", "la contraseña"),
        ("g.7z", "7-Zip", "AES de 256 bits", "la contraseña"),
        ("h.7z", "7-Zip", "AES de 256 bits", "la contraseña"),
        ("k", "Clave privada de OpenSSH", "aes256-ctr", "la contraseña de la clave"),
    ] {
        let f = ficha::analizar(&std::fs::read(d.join(a)).unwrap());
        let c = f.proteccion.clone().unwrap_or_default();
        assert!(f.formato == formato && c.contains(con) && c.contains(falta), "{a}:\n{f}");
        assert!(!format!("{f}").contains(CLAVE));
    }
    for a in ["i.7z", "j.zip", "l", "nota.txt"] {
        let f = ficha::analizar(&std::fs::read(d.join(a)).unwrap());
        assert_eq!(f.proteccion, None, "{a}:\n{f}");
    }
}

/// Cabeceras puestas a mano según su especificación: no hace falta el programa que las escribe.
#[test]
fn cabeceras_de_otros_cifrados() {
    let dice = |b: &[u8]| { let c = firmas::cifrado(b).unwrap_or_else(|| panic!("no se reconoce {:x?}", &b[..b.len().min(12)])); format!("{} / {}", c.con, c.falta) };
    let mut luks = vec![0; 592];
    luks[..8].copy_from_slice(b"LUKS\xba\xbe\0\x01");
    for (i, t) in [(8, "aes"), (40, "xts-plain64"), (72, "sha256")] { luks[i..i + t.len()].copy_from_slice(t.as_bytes()) }
    luks[108..112].copy_from_slice(&64u32.to_be_bytes());
    assert!(dice(&luks).starts_with("LUKS 1: aes-xts-plain64, clave de 512 bits, con sha256"));
    let mut luks2 = vec![0; 4096];
    luks2[..8].copy_from_slice(b"LUKS\xba\xbe\0\x02");
    luks2.extend(br#"{"segments":{"0":{"type":"crypt","encryption":"serpent-xts-plain64"}}}"#);
    assert!(dice(&luks2).starts_with("LUKS 2: serpent-xts-plain64"));
    // KDBX 4: identificador (1), largo (4) y valor.
    let mut k = b"\x03\xd9\xa2\x9a\x67\xfb\x4b\xb5\0\0\x04\0\x02\x10\0\0\0".to_vec();
    k.extend([0xd6, 0x03, 0x8a, 0x2b, 0x8b, 0x6f, 0x4c, 0xb5, 0xa5, 0x24, 0x33, 0x9a, 0x31, 0xdb, 0xb5, 0x9a]);
    assert!(dice(&k).starts_with("ChaCha20 / la contraseña maestra"));
    assert_eq!(dice(b"age-encryption.org/v1\n-> scrypt c2Fs 18\nabc\n--- mac\n"), "ChaCha20-Poly1305 / la contraseña");
    assert!(dice(b"age-encryption.org/v1\n-> X25519 abc\ndef\n--- mac\n").contains("(X25519)"));
    assert!(dice(b"$ANSIBLE_VAULT;1.1;AES256\n6162\n").starts_with("AES256 / "));
    assert!(dice(b"%PDF-1.7\n1 0 obj<</CF<</StdCF<</CFM/AESV3>>>>/V 5>>endobj trailer<</Encrypt 1 0 R>>").starts_with("AES de 256 bits / "));
    assert_eq!(firmas::cifrado(b"%PDF-1.7\ntrailer<</Root 1 0 R>>"), None);
}

#[test]
fn lo_que_no_se_reconoce_se_describe() {
    let t = carpeta();
    haz(t.path(), "openssl", &["rand", "-out", "azar", "300000"]);
    let mut b = std::fs::read(t.path().join("azar")).unwrap();
    // La primera casualidad posible, fuera: así no depende de lo que salga.
    b[..8].copy_from_slice(b"\x99zzzz\x01\x02\x03");
    let f = ficha::analizar(&b);
    assert_eq!((&f.formato[..], &f.decompilable[..]), ("Desconocido", "No: parece cifrado o comprimido: por su contenido no se puede distinguir"), "{f}");
    assert!(f.pistas[0].starts_with("empieza por 99 7a 7a 7a 7a 01") && f.pistas[1].contains("8,0  8,0"), "{:?}", f.pistas);
    assert_eq!(f.proteccion, None);
}

/// Lo que la tabla da por extraíble lo tiene que abrir `lev-paquetes`; lo demás no se promete.
#[test]
fn lo_que_se_dice_que_se_extrae_se_extrae() {
    let t = carpeta();
    let d = t.path();
    haz(d, "tar", &["-cf", "a.tar", "nota.txt"]);
    for (o, a) in [("gzip", "gz"), ("bzip2", "bz2"), ("xz", "xz"), ("zstd", "zst")] { haz(d, "sh", &["-c", &format!("{o} -c nota.txt > a.{a}")]) }
    haz(d, "7z", &["a", "a.7z", "nota.txt"]);
    haz(d, "7z", &["a", "a.zip", "nota.txt"]);
    haz(d, "sh", &["-c", "echo nota.txt | cpio -o -H newc > a.cpio"]);
    haz(d, "sh", &["-c", "echo nota.txt | cpio -o -H crc > b.cpio"]);
    for a in ["a.tar", "a.gz", "a.bz2", "a.xz", "a.zst", "a.7z", "a.zip", "a.cpio", "b.cpio"] {
        let b = std::fs::read(d.join(a)).unwrap();
        assert!(firmas::de(&b).is_some_and(|f| f.se_extrae()), "{a}");
        let e = lev_paquetes::abrir(&b).unwrap_or_else(|e| panic!("{a}: {e}"));
        assert!(e.iter().any(|x| x.datos.starts_with(b"Una nota cualquiera.")), "{a}");
    }
}

/// Contraste de la tabla con `file`, que es la fuente de muchas firmas: `cargo test --test firmas -- --ignored --nocapture`.
#[test]
#[ignore = "informa de lo que dice `file` de cada firma"]
fn que_dice_file() {
    let t = carpeta();
    for (i, f) in firmas::FIRMAS.iter().enumerate() {
        let mut b = vec![0; f.desde];
        b.extend(f.bytes);
        b.resize(b.len().max(70_000), 0);
        let r = t.path().join(format!("{i}"));
        std::fs::write(&r, b).unwrap();
        let o = Command::new("file").arg("-b").arg(&r).output().expect("hace falta file");
        println!("{:<45} {:<20} {}", f.nombre, f.fuente.chars().take(20).collect::<String>(), String::from_utf8_lossy(&o.stdout).trim().chars().take(90).collect::<String>());
    }
}
