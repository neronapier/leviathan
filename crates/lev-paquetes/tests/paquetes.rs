//! Pruebas con paquetes propios (en `datos/`) o construidos aquí. Las del corpus real están al final.
use lev_paquetes::*;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

fn dato(n: &str) -> Vec<u8> {
    std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/datos").join(n)).unwrap()
}
fn gz(b: &[u8]) -> Vec<u8> {
    let mut w = flate2::write::GzEncoder::new(vec![], flate2::Compression::default());
    w.write_all(b).unwrap();
    w.finish().unwrap()
}
fn mapa(a: &Abierto) -> BTreeMap<&str, &[u8]> {
    a.entradas.iter().map(|e| (e.ruta.as_str(), &e.datos[..])).collect()
}
fn todo(b: &[u8]) -> Abierto {
    abrir_con(b, Limites::default()).unwrap()
}
const CHICO: Limites = Limites { bytes: 1 << 20, entradas: 1000 };

/// Cabecera TAR. `tipo`: `0` archivo, `1` enlace duro, `2` enlace simbólico.
fn tar(v: &[(&str, u8, &str, &[u8])]) -> Vec<u8> {
    let mut s = vec![];
    for (n, tipo, destino, d) in v {
        let mut h = [0u8; 512];
        h[..n.len()].copy_from_slice(n.as_bytes());
        h[100..108].copy_from_slice(b"0000644\0");
        h[124..136].copy_from_slice(format!("{:011o}\0", d.len()).as_bytes());
        h[148..156].fill(b' ');
        h[156] = *tipo;
        h[157..157 + destino.len()].copy_from_slice(destino.as_bytes());
        h[257..265].copy_from_slice(b"ustar\x0000");
        let c: u32 = h.iter().map(|x| *x as u32).sum();
        h[148..156].copy_from_slice(format!("{c:06o}\0 ").as_bytes());
        s.extend(h);
        s.extend(*d);
        s.resize(s.len().next_multiple_of(512), 0);
    }
    s.resize(s.len() + 1024, 0);
    s
}
/// ZIP sin comprimir.
fn zip(v: &[(&str, &[u8])]) -> Vec<u8> {
    let (mut s, mut c) = (vec![], vec![]);
    for (n, d) in v {
        let mut suma = flate2::Crc::new();
        suma.update(d);
        let mut m = vec![20, 0, 0, 8, 0, 0, 0, 0, 0, 0];
        m.extend(suma.sum().to_le_bytes());
        m.extend((d.len() as u32).to_le_bytes());
        m.extend((d.len() as u32).to_le_bytes());
        m.extend((n.len() as u16).to_le_bytes());
        m.extend([0, 0]);
        let pos = s.len() as u32;
        s.extend(b"PK\x03\x04");
        s.extend(&m);
        s.extend(n.as_bytes());
        s.extend(*d);
        c.extend(b"PK\x01\x02\x14\0");
        c.extend(&m);
        c.extend([0; 10]);
        c.extend(pos.to_le_bytes());
        c.extend(n.as_bytes());
    }
    let (p, n) = (s.len() as u32, v.len() as u16);
    s.extend(&c);
    s.extend(b"PK\x05\x06\0\0\0\0");
    s.extend(n.to_le_bytes());
    s.extend(n.to_le_bytes());
    s.extend((c.len() as u32).to_le_bytes());
    s.extend(p.to_le_bytes());
    s.extend([0, 0]);
    s
}
fn ar(v: &[(&str, &[u8])]) -> Vec<u8> {
    let mut s = b"!<arch>\n".to_vec();
    for (n, d) in v {
        s.extend(format!("{n:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, 0, 0, 100644, d.len()).as_bytes());
        s.extend(*d);
        if d.len() % 2 == 1 {
            s.push(b'\n');
        }
    }
    s
}
/// CAB con un solo bloque sin comprimir.
fn cab(v: &[(&str, &[u8])]) -> Vec<u8> {
    let datos: Vec<u8> = v.iter().flat_map(|x| x.1).copied().collect();
    let (mut f, mut pos) = (vec![], 0u32);
    for (n, d) in v {
        f.extend((d.len() as u32).to_le_bytes());
        f.extend(pos.to_le_bytes());
        f.extend([0, 0, 0, 0, 0, 0, 0x20, 0]);
        f.extend(n.as_bytes());
        f.push(0);
        pos += d.len() as u32;
    }
    let p_datos = 44 + f.len() as u32;
    let mut s = b"MSCF\0\0\0\0".to_vec();
    s.extend((p_datos + 8 + datos.len() as u32).to_le_bytes());
    s.extend([0; 4]);
    s.extend(44u32.to_le_bytes());
    s.extend([0, 0, 0, 0, 3, 1, 1, 0]);
    s.extend((v.len() as u16).to_le_bytes());
    s.extend([0; 6]);
    s.extend(p_datos.to_le_bytes());
    s.extend([1, 0, 0, 0]);
    s.extend(f);
    s.extend([0; 4]);
    s.extend((datos.len() as u16).to_le_bytes());
    s.extend((datos.len() as u16).to_le_bytes());
    s.extend(datos);
    s
}
fn asar(json: &str, datos: &[u8]) -> Vec<u8> {
    let n = json.len() as u32;
    let r = n.next_multiple_of(4);
    let mut s = vec![];
    for x in [4, r + 8, r + 4, n] {
        s.extend(x.to_le_bytes());
    }
    s.extend(json.as_bytes());
    s.resize(16 + r as usize, 0);
    s.extend(datos);
    s
}
fn universal(v: &[(u32, &[u8])]) -> Vec<u8> {
    let mut s = vec![0xca, 0xfe, 0xba, 0xbe];
    s.extend((v.len() as u32).to_be_bytes());
    let mut pos = 4096u32;
    for (cpu, d) in v {
        for x in [*cpu, 3, pos, d.len() as u32, 12] {
            s.extend(x.to_be_bytes());
        }
        pos += 4096;
    }
    for (k, (_, d)) in v.iter().enumerate() {
        s.resize(4096 * (k + 1), 0);
        s.extend(*d);
    }
    s
}
/// PyInstaller mínimo: un guion, un dato comprimido y un PYZ con un módulo.
fn pyinstaller() -> Vec<u8> {
    let z = |d: &[u8]| {
        let mut w = flate2::write::ZlibEncoder::new(vec![], flate2::Compression::default());
        w.write_all(d).unwrap();
        w.finish().unwrap()
    };
    let magia = [0xcb, 0x0d, 0x0d, 0x0a];
    // PYZ: [("nomina.calculo", (0, posición, tamaño))] en formato marshal.
    let modulo = z(b"codigo-del-modulo");
    let mut pyz = b"PYZ\0".to_vec();
    pyz.extend(magia);
    pyz.extend((17 + modulo.len() as u32).to_be_bytes());
    pyz.resize(17, 0);
    pyz.extend(&modulo);
    pyz.extend(b"[\x01\0\0\0)\x02z\x0enomina.calculo)\x03i\0\0\0\0i\x11\0\0\0i");
    pyz.extend((modulo.len() as u32).to_le_bytes());
    let (mut datos, mut indice) = (vec![], vec![]);
    for (n, tipo, comp, d) in [("principal", b's', 1u8, &b"codigo-principal"[..]), ("datos/tarifas.txt", b'x', 1, b"1200;0.18"), ("PYZ.pyz", b'z', 0, &pyz)] {
        let c = if comp == 1 { z(d) } else { d.to_vec() };
        let largo = (18 + n.len() + 1).next_multiple_of(16);
        for x in [largo, datos.len(), c.len(), d.len()] {
            indice.extend((x as u32).to_be_bytes());
        }
        indice.extend([comp, tipo]);
        indice.extend(n.as_bytes());
        indice.resize(indice.len() + largo - 18 - n.len(), 0);
        datos.extend(c);
    }
    let mut s = b"\x7fELF".to_vec();
    s.resize(200, 0);
    s.extend(&datos);
    s.extend(&indice);
    s.extend(b"MEI\x0c\x0b\x0a\x0b\x0e");
    for x in [datos.len() + indice.len() + 88, datos.len(), indice.len(), 312] {
        s.extend((x as u32).to_be_bytes());
    }
    let mut lib = b"libpython3.12.so.1.0".to_vec();
    lib.resize(64, 0);
    s.extend(lib);
    s
}

/// Paquetes pequeños de cada formato que se puede construir sin herramientas ajenas.
fn muestras() -> Vec<(&'static str, &'static str, Vec<u8>)> {
    let t = tar(&[("./usr/a.txt", b'0', "", b"hola"), ("./usr/b.txt", b'1', "./usr/a.txt", b"")]);
    let mut v = vec![
        ("ZIP", "zip", zip(&[("a.txt", b"hola"), ("d/b.txt", b"adios")])),
        ("JAR", "jar", zip(&[("META-INF/MANIFEST.MF", b"Manifest-Version: 1.0\n"), ("A.class", b"\xca\xfe\xba\xbe")])),
        ("APK", "apk", zip(&[("AndroidManifest.xml", b"\x03\0\x08\0"), ("classes.dex", b"dex\n035\0")])),
        ("Paquete DEB", "deb", ar(&[("debian-binary", b"2.0\n"), ("control.tar.gz", &gz(&tar(&[("control", b'0', "", b"Package: nomina\n")]))), ("data.tar.gz", &gz(&t))])),
        ("Biblioteca estática (ar)", "ar", ar(&[("a.o/", b"objeto")])),
        ("GZIP", "tar.gz", gz(&t)),
        ("TAR", "tar", t),
        ("Cabinet", "cab", cab(&[("a.txt", b"hola"), ("d\\b.txt", b"adios")])),
        ("Electron (asar)", "asar", asar(r#"{"files":{"main.js":{"size":4,"offset":"0"},"d":{"files":{"b.js":{"size":5,"offset":"4"}}}}}"#, b"holaadios")),
        ("Mach-O universal", "fat", universal(&[(0x0100_0007, b"\xcf\xfa\xed\xfeuno"), (0x0100_000c, b"\xcf\xfa\xed\xfedos")])),
        ("PyInstaller", "pyi", pyinstaller()),
        ("ISO 9660", "iso", todo(&dato("muestra.iso.gz")).entradas.remove(0).datos),
    ];
    for (f, n) in [("7-Zip", "muestra.7z"), ("7-Zip", "ppmd.7z"), ("ZIP", "deflate.zip"), ("ZIP", "deflate64.zip"), ("ZIP", "lzma.zip"), ("BZIP2", "muestra.tar.bz2"), ("XZ", "muestra.tar.xz"), ("Zstandard", "muestra.tar.zst"), ("GZIP", "muestra.cpio.gz")] {
        v.push((f, n, dato(n)));
    }
    for (n, _) in UPX {
        v.push(("UPX", n, dato(n)));
    }
    v
}

#[test]
fn reconoce_cada_formato_por_su_contenido() {
    for (f, n, b) in muestras() {
        assert_eq!(reconocer(&b), Some(f), "{n}");
        let a = abrir_con(&b, Limites::default()).unwrap_or_else(|e| panic!("{n}: {e}"));
        assert!(a.formato == f && !a.entradas.is_empty() && a.avisos.is_empty(), "{n}: {:?}", a.avisos);
    }
    for b in [&b""[..], b"PK", b"hola", b"MZ", b"\x7fELF", &[0; 4096], b"El programa UPX! comprime ejecutables"] {
        assert_eq!(reconocer(b), None);
        assert!(abrir(b).is_err());
    }
}

#[test]
fn contenido_igual_con_cada_compresion() {
    let numeros: String = (1..=5000).map(|x| format!("{x}\n")).collect();
    let iso = todo(&dato("muestra.iso.gz")).entradas.remove(0).datos;
    let mut v: Vec<_> = ["muestra.7z", "ppmd.7z", "deflate.zip", "deflate64.zip", "lzma.zip", "muestra.tar.bz2", "muestra.tar.xz", "muestra.tar.zst", "muestra.cpio.gz"].map(|n| (n, dato(n))).into();
    v.push(("iso", iso));
    for (n, b) in v {
        let a = todo(&b);
        let m = mapa(&a);
        assert_eq!(m.keys().copied().collect::<Vec<_>>(), ["a.txt", "sub/numeros.txt", "vacio"], "{n}");
        assert!(m["a.txt"] == "Pérez Juan\n".as_bytes() && m["sub/numeros.txt"] == numeros.as_bytes() && m["vacio"].is_empty(), "{n}");
    }
}

#[test]
fn contenido_de_los_construidos() {
    let v: BTreeMap<_, _> = muestras().into_iter().map(|(_, n, b)| (n, todo(&b))).collect();
    for n in ["zip", "cab"] {
        let m = mapa(&v[n]);
        assert!(m["a.txt"] == b"hola" && m["d/b.txt"] == b"adios" && m.len() == 2, "{n}");
    }
    assert_eq!(mapa(&v["asar"])["d/b.js"], b"adios");
    // El enlace duro se entrega con el contenido de su destino.
    assert!(mapa(&v["tar"])["usr/b.txt"] == b"hola");
    assert!(v["deb"].entradas.iter().any(|e| e.ruta.ends_with("usr/a.txt") && e.datos == b"hola"));
    assert!(v["deb"].entradas.iter().any(|e| e.ruta.ends_with("control") && e.datos == b"Package: nomina\n"));
    let m = mapa(&v["fat"]);
    assert!(m["x86_64"].ends_with(b"uno") && m["arm64"].ends_with(b"dos"));
    let p = &v["pyi"].entradas;
    let hay = |fin: &str, d: &[u8]| p.iter().any(|e| e.ruta.ends_with(fin) && e.datos.ends_with(d));
    assert!(hay("principal.pyc", b"codigo-principal") && hay("datos/tarifas.txt", b"1200;0.18"), "{:?}", v["pyi"]);
    assert!(hay("nomina/calculo.pyc", b"codigo-del-modulo"), "{:?}", v["pyi"]);
}

/// Cada ejecutable empaquetado y la huella de lo que debe salir: la del original, salvo en los PE
/// normales, donde UPX descarta campos y se compara con la salida de `upx -d`.
const UPX: &[(&str, u64)] = &[
    ("libnomina.so.lzma.upx", 0xf5ffd49460ba5e34),
    ("libnomina.so.nrv2b.upx", 0xf5ffd49460ba5e34),
    ("libnomina.so.nrv2d.upx", 0xf5ffd49460ba5e34),
    ("libnomina.so.nrv2e.upx", 0xf5ffd49460ba5e34),
    ("nomina.lzma.upx", 0x2782b468c301e34c),
    ("nomina.nrv2b.upx", 0x2782b468c301e34c),
    ("nomina.nrv2d.upx", 0x2782b468c301e34c),
    ("nomina.nrv2e.upx", 0x2782b468c301e34c),
    ("nomina32.exe.lzma.upx", 0x8d03ac657ca39d8),
    ("nomina32.exe.nrv2b.upx", 0x8d03ac657ca39d8),
    ("nomina32.exe.nrv2d.upx", 0x8d03ac657ca39d8),
    ("nomina32.exe.nrv2e.upx", 0x8d03ac657ca39d8),
    ("nomina64.exe.exacto.upx", 0x27048ed733f9cad4),
    ("nomina64.exe.lzma.upx", 0x59fb6b6e3aa3873a),
    ("nomina64.exe.nrv2b.upx", 0x59fb6b6e3aa3873a),
    ("nomina64.exe.nrv2d.upx", 0x59fb6b6e3aa3873a),
    ("nomina64.exe.nrv2e.upx", 0x59fb6b6e3aa3873a),
];
fn huella(b: &[u8]) -> u64 {
    b.iter().fold(0xcbf2_9ce4_8422_2325, |h, x| (h ^ *x as u64).wrapping_mul(0x100_0000_01b3))
}
#[test]
fn upx_devuelve_el_original() {
    for (n, h) in UPX {
        let a = todo(&dato(n));
        assert!(a.entradas.len() == 1 && a.entradas[0].ruta == "original", "{n}");
        assert_eq!(huella(&a.entradas[0].datos), *h, "{n}");
    }
}
#[test]
fn upx_manipulado_da_un_error_claro() {
    let mut b = dato("nomina64.exe.lzma.upx");
    let i = memchr::memmem::find(&b, b"UPX!").unwrap();
    b[i + 40] ^= 0xff;
    assert!(abrir(&b).unwrap_err().starts_with("UPX: "));
    // Marca borrada: por los nombres de las secciones se sigue sabiendo qué es.
    b[i..i + 4].fill(b'x');
    assert_eq!(reconocer(&b), Some("UPX"));
    assert!(abrir(&b).unwrap_err().contains("cabecera de UPX"));
}

#[test]
fn ninguna_ruta_sale_de_la_carpeta() {
    let malas = ["../../etc/passwd", "/etc/cron.d/x", "..\\..\\Windows\\x.dll", "C:\\Windows\\y.dll", "a/../../b", "./../c", "\\\\servidor\\z", "d/\u{1}e", "..", "/"];
    let datos: Vec<(&str, &[u8])> = malas.iter().map(|n| (*n, n.as_bytes())).collect();
    let en_tar: Vec<_> = malas.iter().map(|n| (*n, b'0', "", n.as_bytes())).collect();
    let en_asar = asar(r#"{"files":{"..":{"files":{"x":{"size":1,"offset":"0"}}},"/abs":{"size":1,"offset":"1"}}}"#, b"xy");
    for (n, b, cuantos) in [("zip", zip(&datos), 9), ("tar", tar(&en_tar), 9), ("cab", cab(&datos), 9), ("asar", en_asar, 2)] {
        let a = todo(&b);
        assert!(a.entradas.len() >= cuantos, "{n}: {:?}", a);
        for e in &a.entradas {
            assert!(!e.ruta.starts_with('/') && !e.ruta.contains([':', '\\']) && !e.ruta.chars().any(char::is_control), "{n}: {}", e.ruta);
            assert!(e.ruta.split('/').all(|c| !matches!(c, "" | "." | "..")), "{n}: {}", e.ruta);
        }
    }
    // Los enlaces simbólicos no se siguen ni se entregan como archivos, y se avisa.
    let a = todo(&tar(&[("e", b'2', "/etc", b""), ("e/passwd", b'0', "", b"x"), ("f", b'0', "", b"y")]));
    assert!(!mapa(&a).contains_key("e") && !a.avisos.is_empty());
}

#[test]
fn nombres_repetidos_no_se_pisan() {
    let a = todo(&zip(&[("a", b"1"), ("a", b"2"), ("./a", b"3")]));
    assert!(mapa(&a).len() == 3 && a.entradas.len() == 3);
}

#[test]
fn las_bombas_se_cortan_en_el_limite() {
    let ceros = vec![0; 64 << 20];
    let dentro = tar(&[("ceros", b'0', "", &ceros)]);
    let b = gz(&dentro);
    let t = std::time::Instant::now();
    assert!(abrir_con(&b, CHICO).unwrap_err().contains("máximo"));
    // Comprimido dos veces.
    assert!(abrir_con(&gz(&b), CHICO).map_or(true, |a| a.entradas.iter().map(|e| e.datos.len()).sum::<usize>() <= 1 << 20));
    let muchos = "x".repeat(3000);
    let v: Vec<(&str, &[u8])> = (1..3000).map(|k| (&muchos[..k], &b""[..])).collect();
    assert!(abrir_con(&zip(&v), CHICO).map_or(true, |a| a.entradas.len() <= 1000 && !a.avisos.is_empty()));
    // Todas las entradas de un asar apuntan a los mismos bytes.
    let j: Vec<String> = (0..900).map(|k| format!(r#""f{k}":{{"size":10000,"offset":"0"}}"#)).collect();
    let r = abrir_con(&asar(&format!(r#"{{"files":{{{}}}}}"#, j.join(",")), &[7; 10000]), CHICO);
    assert!(r.map_or(true, |a| a.entradas.len() <= 105 && !a.avisos.is_empty()));
    for (n, _) in UPX {
        let l = Limites { bytes: 10_000, entradas: 10 };
        assert!(abrir_con(&dato(n), l).unwrap_err().contains("máximo"), "{n}");
    }
    assert!(t.elapsed().as_secs() < 20);
}

#[test]
fn mismo_resultado_siempre() {
    for (_, n, b) in muestras() {
        let r = todo(&b).entradas;
        assert!((0..5).into_par_iter().all(|_| todo(&b).entradas == r), "{n}");
    }
}

/// Generador reproducible (xorshift).
struct Azar(u64);
impl Azar {
    fn hasta(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n.max(1) as u64) as usize
    }
}
/// Los `panic` nacidos en este crate; los de las bibliotecas de códecs se convierten en error.
static PROPIOS: AtomicUsize = AtomicUsize::new(0);
fn vigilar() {
    static UNA: std::sync::Once = std::sync::Once::new();
    UNA.call_once(|| {
        std::panic::set_hook(Box::new(|i| {
            let l = i.location().unwrap();
            // Las rutas de las dependencias son absolutas; las de este crate, relativas.
            if l.file().starts_with("tests/") {
                eprintln!("{i}");
            } else if !l.file().starts_with('/') {
                PROPIOS.fetch_add(1, Relaxed);
                eprintln!("panic en {l}: {i}");
            } else if !l.file().contains("registry") {
                PROPIOS.fetch_add(1, Relaxed);
                eprintln!("panic de la biblioteca estándar: {i}\n{}", std::backtrace::Backtrace::force_capture());
            }
        }))
    });
}
/// Trunca y altera `b` de `n` maneras; devuelve (abiertos, rechazados, el más lento en ms).
fn danar(nombre: &str, b: &[u8], n: usize) -> (usize, usize, u128) {
    vigilar();
    let mut h = DefaultHasher::new();
    nombre.hash(&mut h);
    let semilla = h.finish() | 1;
    // Bloques con ceros y no ceros mezclados: índices y tablas, no contenido comprimido.
    let tablas: Vec<usize> = (0..b.len() / 4096)
        .filter(|k| (400..4000).contains(&b[k * 4096..(k + 1) * 4096].iter().filter(|x| **x == 0).count()))
        .collect();
    // Hilos propios: con rayon, cada medida incluiría trabajo robado a otras variantes.
    let hilos = std::thread::available_parallelism().map_or(4, |x| x.get()).min(8);
    let una = |k: usize| -> (bool, u128) {
            let mut z = Azar(semilla.wrapping_mul(2 * k as u64 + 1) | 1);
            let mut m = b.to_vec();
            if k % 4 == 0 {
                m.truncate(z.hasta(b.len()));
            } else {
                for _ in 0..1 + z.hasta(6) {
                    // La mitad de las veces, en el principio o el final, donde están las cabeceras.
                    let i = match z.hasta(6) {
                        0 => z.hasta(b.len().min(1024)),
                        1 => b.len() - 1 - z.hasta(b.len().min(1024)),
                        2 | 3 if !tablas.is_empty() => tablas[z.hasta(tablas.len())] * 4096 + z.hasta(4096),
                        _ => z.hasta(b.len()),
                    };
                    match z.hasta(3) {
                        0 => m[i] ^= 1 << z.hasta(8),
                        1 => m[i] = [0, 1, 0x7f, 0x80, 0xff][z.hasta(5)],
                        _ => {
                            let f = (i + 4).min(m.len());
                            m[i..f].fill([0, 0xff][z.hasta(2)]);
                        }
                    }
                }
            }
            let t = std::time::Instant::now();
            let r = abrir_con(&m, Limites { bytes: 256 << 20, entradas: 20_000 });
            (r.is_ok(), t.elapsed().as_millis())
    };
    let una = &una;
    let r: Vec<_> = std::thread::scope(|e| {
        let v: Vec<_> = (0..hilos).map(|h| e.spawn(move || (h..n).step_by(hilos).map(una).collect::<Vec<_>>())).collect();
        v.into_iter().flat_map(|x| x.join().unwrap()).collect()
    });
    let bien = r.iter().filter(|x| x.0).count();
    (bien, n - bien, r.iter().map(|x| x.1).max().unwrap_or(0))
}

#[test]
fn datos_danados_sin_panic_ni_bloqueo() {
    for (_, n, b) in muestras() {
        let veces = if b.len() > 100_000 { 200 } else { 1500 };
        let (_, _, ms) = danar(n, &b, veces);
        assert!(ms < 5000, "{n}: {ms} ms");
        assert_eq!(PROPIOS.load(Relaxed), 0, "{n}");
    }
    // Lo que va dentro de una compresión se daña aparte, para llegar al lector de cada formato.
    for n in ["muestra.cpio.gz"] {
        let mut d = vec![];
        std::io::Read::read_to_end(&mut flate2::read::GzDecoder::new(&dato(n)[..]), &mut d).unwrap();
        danar(n, &d, 1500);
    }
    assert_eq!(PROPIOS.load(Relaxed), 0);
}

// ---------------------------------------------------------------- corpus real

/// Carpetas con paquetes reales, separadas por «:», en `LEV_MUESTRAS`.
fn corpus() -> Vec<PathBuf> {
    fn ver(d: &Path, v: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(d).unwrap().flatten() {
            if e.file_type().unwrap().is_dir() { ver(&e.path(), v) } else { v.push(e.path()) }
        }
    }
    let mut v = vec![];
    std::env::var("LEV_MUESTRAS").expect("falta LEV_MUESTRAS").split(':').for_each(|d| ver(Path::new(d), &mut v));
    v.sort();
    v.retain(|p| std::fs::read(p).is_ok_and(|b| reconocer(&b).is_some()));
    assert!(!v.is_empty(), "sin muestras");
    v
}

/// 7z solo hace de oráculo: todo contenido que él extrae debe estar en lo nuestro.
#[test]
#[ignore = "necesita LEV_MUESTRAS y 7z"]
fn corpus_igual_que_7z() {
    let mut mal = vec![];
    for p in corpus() {
        let b = std::fs::read(&p).unwrap();
        let n = p.file_name().unwrap().to_string_lossy().into_owned();
        let t = std::time::Instant::now();
        let a = match abrir_con(&b, Limites::default()) {
            Ok(a) => a,
            Err(e) => {
                println!("{n}: {e}");
                mal.push(n);
                continue;
            }
        };
        let ms = t.elapsed().as_millis();
        let d = tempfile::tempdir().unwrap();
        let ok = std::process::Command::new("7z").args(["x", "-y", "-bd", "-sns-"]).arg(format!("-o{}", d.path().display())).arg(&p).output().unwrap().status.success();
        fn hojas(d: &Path, v: &mut Vec<Vec<u8>>) {
            for e in std::fs::read_dir(d).unwrap().flatten() {
                let t = e.file_type().unwrap();
                if t.is_dir() {
                    hojas(&e.path(), v)
                } else if t.is_file() {
                    let b = std::fs::read(e.path()).unwrap_or_default();
                    // 7z deja el paquete interior sin abrir.
                    match reconocer(&b) {
                        Some("TAR" | "CPIO") => v.extend(abrir(&b).unwrap_or_default().into_iter().map(|e| e.datos)),
                        _ => v.push(b),
                    }
                }
            }
        }
        let mut suyos = vec![];
        hojas(d.path(), &mut suyos);
        let nuestros: BTreeSet<u64> = a.entradas.iter().map(|e| huella(&e.datos)).collect();
        let faltan = suyos.iter().filter(|x| !x.is_empty() && !nuestros.contains(&huella(x))).count();
        println!("{n}: {}: {} entradas, {ms} ms; 7z {} (faltan {faltan}, completo: {ok}); avisos {:?}", a.formato, a.entradas.len(), suyos.len(), a.avisos);
        if faltan > 0 {
            mal.push(n);
        }
    }
    assert!(mal.is_empty(), "{mal:?}");
}

#[test]
#[ignore = "necesita LEV_MUESTRAS"]
fn corpus_danado_sin_panic() {
    for p in corpus() {
        let b = std::fs::read(&p).unwrap();
        let n = p.file_name().unwrap().to_string_lossy().into_owned();
        let veces = (2_000_000_000 / b.len().max(1)).clamp(24, 3000);
        let (si, no, ms) = danar(&n, &b, veces);
        println!("{n}: {si} abiertos, {no} rechazados, máximo {ms} ms");
        assert_eq!(PROPIOS.load(Relaxed), 0, "{n}");
        assert!(ms < 30_000, "{n}: {ms} ms");
    }
}
