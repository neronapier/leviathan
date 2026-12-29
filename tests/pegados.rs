//! Datos pegados detrás de un ejecutable y archivos de datos de juegos, con la aplicación entera. Todo está hecho aquí.
use leviathan::analisis::{analizar, Contenido, Control, Documento};
use leviathan::pegados::buscar;
use leviathan::verificar::Opciones;
use std::path::Path;

fn abrir(ruta: &Path, salida: &Path) -> Vec<Documento> {
    analizar(ruta, salida, &Opciones { entradas: 20, demostrar: false, ..Default::default() }, &Control::default()).unwrap()
}
/// DLL de 32 bits con una función que suma sus dos parámetros. `extra` va detrás de su única sección.
fn dll(extra: &[u8]) -> Vec<u8> {
    let mut b = vec![0u8; 0x400];
    let mut pon = |i: usize, v: &[u8]| b[i..i + v.len()].copy_from_slice(v);
    let n = |x: u32| x.to_le_bytes();
    pon(0, b"MZ");
    pon(0x3c, &n(0x40));
    pon(0x40, b"PE\0\0\x4c\x01\x01\0");
    pon(0x54, &[0xe0, 0, 0x02, 0x21, 0x0b, 1]);
    for (i, v) in [(4, 0x200), (16, 0x1000), (20, 0x1000), (28, 0x1000_0000), (32, 0x1000), (36, 0x200), (40, 5), (48, 5), (56, 0x2000), (60, 0x200), (68, 2), (72, 0x10_0000), (76, 0x1000), (80, 0x10_0000), (84, 0x1000), (92, 16)] { pon(0x58 + i, &n(v)) }
    pon(0x138, b".text\0\0\0");
    for (i, v) in [(8, 0x20), (12, 0x1000), (16, 0x200), (20, 0x200), (36, 0x6000_0020)] { pon(0x138 + i, &n(v)) }
    pon(0x200, &[0x8b, 0x44, 0x24, 4, 3, 0x44, 0x24, 8, 0xc2, 8, 0]);
    b.extend(extra);
    b
}
/// ELF de 64 bits con un solo segmento.
fn elf(extra: &[u8]) -> Vec<u8> {
    let mut b = vec![0u8; 0x90];
    let mut pon = |i: usize, v: &[u8]| b[i..i + v.len()].copy_from_slice(v);
    pon(0, &[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    pon(16, &[2, 0, 62, 0, 1, 0, 0, 0, 0x78, 0, 0x40]);
    pon(32, &[64]);
    pon(52, &[64, 0, 56, 0, 1, 0, 64]);
    pon(64, &[1, 0, 0, 0, 5]);
    pon(64 + 16, &[0, 0, 0x40]);
    pon(64 + 24, &[0, 0, 0x40]);
    for i in [32, 40] { pon(64 + i, &[0x90]) }
    pon(0x78, &[0x31, 0xc0, 0xc3]);
    b.extend(extra);
    b
}
fn tar(n: &str, d: &[u8]) -> Vec<u8> {
    let mut h = vec![0u8; 512];
    h[..n.len()].copy_from_slice(n.as_bytes());
    h[100..108].copy_from_slice(b"0000644\0");
    h[124..136].copy_from_slice(format!("{:011o}\0", d.len()).as_bytes());
    h[148..156].fill(b' ');
    h[156] = b'0';
    h[257..265].copy_from_slice(b"ustar\x0000");
    let c: u32 = h.iter().map(|x| *x as u32).sum();
    h[148..156].copy_from_slice(format!("{c:06o}\0 ").as_bytes());
    h.extend(d);
    h.resize(h.len().next_multiple_of(512) + 1024, 0);
    h
}
/// La caja de MPQ de `lev-paquetes`, hecha con contenido propio.
fn mpq() -> Vec<u8> {
    let b = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("crates/lev-paquetes/tests/datos/mpq.tar.xz")).unwrap();
    lev_paquetes::abrir(&b).unwrap().into_iter().find(|e| e.ruta == "v0.mpq").unwrap().datos
}
fn en_mapa(b: &[u8]) -> Vec<u8> {
    let mut v = b"HM3W\0\0\0\0Mapa de prueba\0".to_vec();
    v.resize(512, 0);
    v.extend(b);
    v
}

#[test]
fn se_mide_donde_acaba_el_programa() {
    for f in [dll as fn(&[u8]) -> Vec<u8>, elf] {
        let n = f(&[]).len();
        assert!(buscar(&f(&[])).is_none());
        assert!(buscar(&f(&[0; 700])).is_none(), "el relleno no es nada pegado");
        let p = buscar(&f(&[0xAB; 700])).unwrap();
        assert_eq!((p.desde, p.largo, p.abre), (n, 700, None));
        assert!(p.que.contains("no se reconoce; empieza por ab ab"), "{}", p.que);
        let p = buscar(&f(&tar("nota.txt", b"hola"))).unwrap();
        assert_eq!((&p.que[..], p.abre), ("TAR", Some(n)));
        // Detrás de una configuración, como en los autoextraíbles.
        let p = buscar(&f(&[&b";!@Install@!UTF-8!\nTitle=\"Prueba\"\n;!@InstallEnd@!"[..], &en_mapa(&mpq())].concat())).unwrap();
        assert!(p.que.contains("Warcraft III") && p.abre > Some(n), "{p:?}");
        assert!(buscar(&f(&[&[0, 0, 0, 0, 0xef, 0xbe, 0xad, 0xde][..], b"NullsoftInst", &[1; 90]].concat())).unwrap().que.contains("NSIS"));
        assert_eq!(buscar(&f(&dll(&[]))).unwrap().que, "otro programa (PE)");
    }
}
/// La firma digital va detrás de las secciones: no es nada pegado, pero lo de entre medias sí.
#[test]
fn con_firma_digital() {
    let firmado = |extra: &[u8], cola: &[u8]| {
        let mut b = dll(extra);
        let i = b.len() as u32;
        b[0x58 + 96 + 32..][..4].copy_from_slice(&i.to_le_bytes());
        b[0x58 + 96 + 36..][..4].copy_from_slice(&64u32.to_le_bytes());
        b.extend([64, 0, 0, 0, 0, 2, 2, 0]);
        b.extend([0x30; 56]);
        assert!(goblin::Object::parse(&b).is_ok());
        b.extend(cola);
        b
    };
    assert!(buscar(&firmado(&[], &[])).is_none());
    let p = buscar(&firmado(&[7; 800], &[])).unwrap();
    assert_eq!((p.desde, p.largo), (0x400, 800));
    let p = buscar(&firmado(&[], &[7; 90])).unwrap();
    assert_eq!((p.desde, p.largo), (0x440, 90));
}
#[test]
fn danado_sin_panic() {
    for b in [dll(&tar("nota.txt", b"hola")), elf(&tar("nota.txt", b"hola"))] {
        for i in 0..b.len().min(0x240) {
            for x in [0, 0x7f, 0xff] {
                let mut d = b.clone();
                d[i] = x;
                let _ = buscar(&d);
            }
            let _ = buscar(&b[..i]);
        }
    }
}
/// El programa se decompila igual, se avisa de lo que lleva detrás y se abre entero.
#[test]
fn dll_con_un_mapa_detras() {
    let d = tempfile::tempdir().unwrap();
    let mut b = dll(&en_mapa(&mpq()));
    b.extend(b"W3XG\r\n\x1a\n\x02\0\x68\0\x0d\0\0\0");
    b.extend(100u32.to_le_bytes());
    b.extend([0xA5; 310]);
    std::fs::write(d.path().join("cargador.mix"), &b).unwrap();
    let docs = abrir(&d.path().join("cargador.mix"), &d.path().join("s"));
    let Contenido::Nativo { programa, aviso: Some(a), .. } = &docs[0].contenido else { panic!("sin programa o sin aviso") };
    assert!(!programa.funciones.is_empty());
    for t in ["cargador.mix: detrás del programa hay ", "Mapa de Warcraft III, que se abre aparte", "1 registros W3XG, 330 bytes: contenido cifrado"] { assert!(a.contains(t), "{t}: {a}") }
    assert!(docs[0].ficha.pistas.iter().any(|p| p.contains("detrás del programa")));
    let r = d.path().join("s/recursos/cargador.mix.pegado");
    // Salen también los que no son recursos conocidos.
    assert_eq!(std::fs::read(r.join("carpeta/movida.txt")).unwrap(), std::fs::read(r.join("zlib.txt")).unwrap());
    assert!(r.join("ceros.dat").exists() || r.join("crudo.dat").exists());
    let Contenido::Recursos(v) = &docs.iter().find(|d| d.nombre == "Recursos").unwrap().contenido else { panic!() };
    assert_eq!(v.len(), 17);
    let t = v.iter().find(|r| r.ruta.ends_with("zlib.txt")).unwrap();
    assert_eq!((&t.formato[..], t.notas.len()), ("Texto", 0));
}
#[test]
fn mapa_suelto() {
    let d = tempfile::tempdir().unwrap();
    std::fs::write(d.path().join("prueba.w3x"), en_mapa(&mpq())).unwrap();
    let docs = abrir(&d.path().join("prueba.w3x"), &d.path().join("s"));
    let Contenido::Recursos(v) = &docs[0].contenido else { panic!("{}", docs[0].nombre) };
    assert_eq!(v.len(), 17);
    // Sin ningún programa, lo que no se puede abrir se dice igual.
    let mut b = en_mapa(&mpq());
    b.extend(b"W3XG\r\n\x1a\n\x02\0\x68\0\x0d\0\0\0");
    b.extend([&100u32.to_le_bytes()[..], &[0xA5; 310]].concat());
    std::fs::write(d.path().join("otra.w3x"), b).unwrap();
    let docs = abrir(&d.path().join("otra.w3x"), &d.path().join("s2"));
    let Contenido::Recursos(v) = &docs[0].contenido else { panic!("{}", docs[0].nombre) };
    assert!(v.len() == 18 && v[0].ruta == "otra.w3x" && v[0].notas[0].contains("1 registros W3XG"), "{:?}", v[0].notas);
    let f = leviathan::ficha::analizar(&en_mapa(&mpq()));
    assert_eq!((&f.formato[..], &f.tipo[..]), ("Mapa de Warcraft III", "Paquete o archivo comprimido"));
}
