//! Archivos propios de `tests/datos` (hechos con sqlite3, windres, glslc, Blender, ImageMagick y ffmpeg).
use lev_recursos::{Clase, Recurso, interpretar, reconocer};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};

fn dato(n: &str) -> Vec<u8> {
    std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/datos").join(n)).unwrap()
}
fn abre(n: &str) -> Recurso {
    interpretar(&dato(n)).unwrap_or_else(|e| panic!("{n}: {e}"))
}
fn derivado(r: &Recurso, fin: &str) -> Vec<u8> {
    r.abiertos.iter().find(|d| d.ruta.ends_with(fin)).unwrap_or_else(|| panic!("falta {fin}")).datos.clone()
}
fn texto(r: &Recurso, fin: &str) -> String {
    String::from_utf8(derivado(r, fin)).unwrap()
}

#[test]
fn reconoce_por_contenido() {
    for (n, f, c) in [
        ("t.png", "PNG", Clase::Imagen), ("t.jpg", "JPEG", Clase::Imagen), ("t.gif", "GIF", Clase::Imagen), ("t.webp", "WebP", Clase::Imagen), ("t.psd", "Photoshop PSD", Clase::Imagen),
        ("t.tif", "TIFF", Clase::Imagen), ("t.ico", "ICO", Clase::Imagen), ("t.bmp", "BMP", Clase::Imagen), ("t.wav", "WAV", Clase::Audio), ("t.flac", "FLAC", Clase::Audio),
        ("t.mp3", "MP3", Clase::Audio), ("a.mid", "MIDI", Clase::Audio), ("t.dds", "DDS", Clase::Textura), ("malla.glb", "GLB", Clase::Malla), ("malla.fbx", "FBX", Clase::Malla),
        ("vert.spv", "SPIR-V", Clase::Sombreador), ("a.db", "SQLite", Clase::BaseDeDatos), ("nomina.dll", "Recursos de PE", Clase::RecursosPe),
    ] {
        let r = abre(n);
        assert!(r.formato.starts_with(f) && r.clase == c, "{n}: {} {:?}", r.formato, r.clase);
        assert!(reconocer(&dato(n)).is_some());
    }
    for b in [&b""[..], b"\0", b"MZ", b"hola, esto es texto", &[0xff; 64], &[0; 4096]] {
        assert!(interpretar(b).is_err());
    }
}
#[test]
fn imagenes_dan_sus_dimensiones() {
    for n in ["t.png", "t.jpg", "t.gif", "t.webp", "t.psd", "t.tif", "t.bmp", "t.exr"] {
        let r = abre(n);
        assert_eq!((r.dato("ancho"), r.dato("alto")), (Some("7"), Some("5")), "{n}");
    }
}
#[test]
fn medios_dan_su_duracion() {
    for (n, s) in [("t.wav", 0.3), ("t.aiff", 0.3), ("t.flac", 0.3), ("t.ogg", 0.3), ("t.mp3", 0.3), ("a.mid", 2.0), ("t.mp4", 0.4), ("t.mkv", 0.4), ("t.avi", 0.5), ("t.flv", 0.4)] {
        let r = abre(n);
        let d = r.dato("duración").unwrap_or_else(|| panic!("{n} sin duración"));
        let v: f64 = d.split(' ').next().unwrap().split(':').fold(0.0, |a, x| a * 60.0 + x.parse::<f64>().unwrap());
        assert!((v - s).abs() < 0.08, "{n}: {d}");
    }
}
#[test]
fn recursos_de_pe_a_rc() {
    let r = abre("nomina.dll");
    assert_eq!(r.dato("CompanyName"), Some("Pérez S.A."));
    assert_eq!(r.dato("versión del archivo"), Some("1.2.3.4"));
    let rc = texto(&r, "recursos.rc");
    for s in [
        "MENUITEM \"&Abrir\\tCtrl+A\", 100, CHECKED", "POPUP \"Más \"\"cosas\"\"\"", "MENUITEM \"x\", 200, 0x200, 0x8", "CAPTION \"Nómina de Pérez\"", "FONT 8, \"MS Shell Dlg\", 400, 1, 1",
        "CONTROL \"\", 102, \"SYSLISTVIEW32\", 0x50800000, 1, 2, 3, 4, 0x200, 33", "17, \"Línea\\r\\nñ 漢字 \\\\ \"\"q\"\"\"", "116, 101, VIRTKEY, SHIFT, CONTROL", "FILEVERSION 1,2,3,4",
        "VALUE \"Translation\", 0xc0a, 0x4b0",
    ] {
        assert!(rc.contains(s), "falta {s}\n{rc}");
    }
    let ico = interpretar(&derivado(&r, ".ico")).unwrap();
    assert_eq!(ico.formato, "ICO");
    assert!(interpretar(&derivado(&r, ".bmp")).is_ok());
}
#[test]
fn sqlite_vuelca_todo() {
    let r = abre("a.db");
    let s = texto(&r, "volcado.sql");
    for t in ["'Gonzales Alberto'", "'O''Hara, \"Ana\"'", "X'00ff'", "X'000000'", "CREATE VIEW v", "CREATE INDEX i"] {
        assert!(s.to_lowercase().contains(&t.to_lowercase()), "falta {t}");
    }
    // Filas que ocupan páginas de desbordamiento, y la columna añadida después.
    assert_eq!(s.matches(&"x".repeat(900)).count(), 3);
    assert_eq!(texto(&r, "sr.csv").replace('\r', "").trim(), "a,b,c\ny,1,7\nz,2,7");
}
#[test]
fn sombreadores_reflejan_y_traducen() {
    let r = abre("vert.spv");
    assert!(r.metadatos.iter().any(|(k, v)| k == "búfer uniforme" && v.contains("conjunto 0, enlace 0")));
    assert!(texto(&r, ".glsl").contains("gl_Position") && texto(&r, ".wgsl").contains("@vertex"));
    let c = abre("comp.spv");
    assert_eq!(c.dato("grupo local"), Some("8x4x1"));
    assert!(texto(&c, ".glsl").contains("local_size_x = 8"));
}
#[test]
fn mallas_a_obj() {
    // La escena: un cubo de 12 triángulos y un cilindro de 32 lados con 124.
    let r = abre("malla.glb");
    assert_eq!(r.dato("caras"), Some("136"));
    let o = interpretar(&derivado(&r, ".obj")).unwrap();
    assert_eq!((o.formato, o.dato("caras")), ("OBJ", Some("136")));
    let f = abre("malla.fbx");
    assert_eq!((f.dato("vértices"), f.dato("caras")), (Some("72"), Some("40")));
}

fn dds(dxgi: u32, ancho: u32, alto: u32, bloques: &[u8]) -> Vec<u8> {
    let mut d = b"DDS ".to_vec();
    let mut c = vec![124, 0x1007, alto, ancho, 0, 0, 1];
    c.extend([0; 11]);
    c.extend([32, 4, u32::from_le_bytes(*b"DX10"), 0, 0, 0, 0, 0, 0x1000, 0, 0, 0, 0, dxgi, 3, 0, 1, 0]);
    c.iter().for_each(|x| d.extend(x.to_le_bytes()));
    d.extend(bloques);
    d
}
fn pixeles(r: &Recurso) -> Vec<[u8; 4]> {
    image::load_from_memory(&derivado(r, ".png")).unwrap().to_rgba8().pixels().map(|p| p.0).collect()
}
#[test]
fn bc3_no_usa_el_modo_de_tres_colores() {
    // Color 0 < color 1: en BC1 el índice 3 es transparente; en BC3 sigue siendo una mezcla.
    let color = [0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff];
    let b3 = pixeles(&interpretar(&dds(77, 4, 4, &[&[255, 255, 0, 0, 0, 0, 0, 0][..], &color].concat())).unwrap());
    assert_eq!(b3, [[170, 170, 170, 255]; 16]);
    assert_eq!(pixeles(&interpretar(&dds(71, 4, 4, &color)).unwrap()), [[0; 4]; 16]);
}
#[test]
fn bc6h_modo_directo() {
    // Modo 3 con los dos extremos a cero salvo el rojo, al máximo: 65504 recortado a 255.
    let v: u128 = 3 | 0x3ff << 5 | 0x3ff << 35;
    let r = interpretar(&dds(95, 4, 4, &v.to_le_bytes())).unwrap();
    assert_eq!(pixeles(&r), [[255, 0, 0, 255]; 16]);
}
#[test]
fn dbase_con_relleno_de_ceros() {
    let mut d = vec![3, 126, 1, 1, 2, 0, 0, 0, 65, 0, 9, 0];
    d.resize(32, 0);
    d.extend(b"NOMBRE\0\0\0\0\0C\0\0\0\0\x08");
    d.resize(64, 0);
    d.push(13);
    d.extend(b" Luis\0\0\0\0* borrado");
    assert_eq!(texto(&interpretar(&d).unwrap(), ".csv").trim(), "NOMBRE\nLuis");
}
#[test]
fn tamanos_enormes_dan_error_y_no_memoria() {
    for f in [71, 95, 98, 28] {
        let r = interpretar(&dds(f, u32::MAX, u32::MAX, &[0; 64]));
        assert!(r.is_err() || r.is_ok_and(|r| r.abiertos.is_empty() && !r.notas.is_empty()));
    }
}
#[test]
fn fuente_con_rangos_imposibles_no_bloquea() {
    // cmap de formato 12 con mil grupos de 0 a 0xffffffff.
    let mut cmap = vec![0, 0, 0, 1, 0, 3, 0, 10, 0, 0, 0, 12, 0, 12, 0, 0];
    [16 + 12_000u32, 0, 1000].iter().for_each(|x| cmap.extend(x.to_be_bytes()));
    (0..1000).for_each(|_| [0, u32::MAX, 1].iter().for_each(|x| cmap.extend(x.to_be_bytes())));
    let mut head = vec![0; 54];
    head[18] = 4;
    let mut hhea = vec![0; 36];
    hhea[35] = 1;
    let tablas = [(b"cmap", cmap), (b"head", head), (b"hhea", hhea), (b"maxp", vec![0, 0, 0x50, 0, 0, 2])];
    let mut f = vec![0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0];
    let mut i = 12 + 16 * 4;
    for (t, d) in &tablas {
        f.extend(*t);
        [0, i as u32, d.len() as u32].iter().for_each(|x| f.extend(x.to_be_bytes()));
        i += d.len();
    }
    tablas.iter().for_each(|(_, d)| f.extend(d));
    let r = interpretar(&f).unwrap();
    assert_eq!((r.dato("caracteres"), r.notas.len()), (Some("0"), 1));
}

// ------------------------------------------------------------------ entradas dañadas

static FALLOS: Mutex<Vec<String>> = Mutex::new(Vec::new());
/// Apunta los pánicos nacidos en este crate: `interpretar` los convierte en error, pero son fallos.
fn vigila() {
    let previo = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |i| {
        if i.location().is_some_and(|l| l.file().starts_with("tests/")) {
            previo(i);
        }
        if let Some(l) = i.location() && (l.file().starts_with("src/") || l.file().contains("lev-recursos/src")) {
            FALLOS.lock().unwrap().push(format!("{l}"));
        }
    }));
}
struct Azar(u64);
impl Azar {
    fn n(&mut self, tope: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % tope.max(1) as u64) as usize
    }
}
fn danar(b: &[u8], a: &mut Azar) -> Vec<u8> {
    let mut v = b.to_vec();
    if a.n(4) == 0 {
        v.truncate(a.n(b.len() + 1));
    }
    let zona = if a.n(2) == 0 { v.len().min(512) } else { v.len() };
    for _ in 0..1 + a.n(8) {
        if zona < 4 {
            break;
        }
        let i = a.n(zona - 3);
        match a.n(4) {
            0 => v[i] = a.n(256) as u8,
            1 => v[i..i + 4].fill(0xff),
            2 => v[i..i + 4].fill(0),
            _ => v[i] ^= 1 << a.n(8),
        }
    }
    v
}
fn machaca(archivos: &[PathBuf], veces: usize) {
    vigila();
    let mut lentos = vec![];
    for (k, p) in archivos.iter().enumerate() {
        let b = std::fs::read(p).unwrap();
        let mut a = Azar(0x9e3779b97f4a7c15 ^ k as u64);
        for i in 0..veces {
            let v = danar(&b, &mut a);
            let t = Instant::now();
            _ = interpretar(&v);
            if t.elapsed() > Duration::from_secs(5) {
                lentos.push(format!("{} vuelta {i}: {:?}", p.display(), t.elapsed()));
            }
        }
    }
    let mut f = std::mem::take(&mut *FALLOS.lock().unwrap());
    f.sort();
    f.dedup();
    assert!(f.is_empty() && lentos.is_empty(), "pánicos: {f:#?}\nlentos: {lentos:#?}");
}
fn lista(d: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(d).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file()).collect();
    v.sort();
    v
}
#[test]
fn entradas_danadas_sin_panico() {
    machaca(&lista(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/datos")), 150);
}
#[test]
#[ignore = "necesita LEV_RECURSOS_CORPUS=carpeta1:carpeta2"]
fn corpus_danado_sin_panico() {
    let v = std::env::var("LEV_RECURSOS_CORPUS").unwrap();
    let veces = std::env::var("VECES").ok().and_then(|x| x.parse().ok()).unwrap_or(30);
    v.split(':').for_each(|d| machaca(&lista(Path::new(d)), veces));
}
#[test]
fn mismo_resultado_siempre() {
    for p in lista(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/datos")) {
        let b = std::fs::read(&p).unwrap();
        let v = || { let r = interpretar(&b).unwrap(); (r.metadatos, r.notas, r.abiertos.into_iter().map(|d| (d.ruta, d.datos)).collect::<Vec<_>>()) };
        assert!(v() == v(), "{}", p.display());
    }
}

// ------------------------------------------------------------------ Warcraft III

fn numeros(v: &[u32]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_le_bytes()).collect()
}
/// Cabecera de BLP1 con un solo nivel, que empieza en `pos`.
fn blp1(clase: u32, bits: u32, a: u32, h: u32, pos: u32, n: u32) -> Vec<u8> {
    let mut b = [&b"BLP1"[..], &numeros(&[clase, bits, a, h, 4, 1, pos])].concat();
    b.resize(92, 0);
    b.extend(numeros(&[n]));
    b.resize(156, 0);
    b
}
fn puntos(r: &Recurso) -> Vec<[u8; 4]> {
    image::load_from_memory(&derivado(r, "imagen.png")).unwrap().to_rgba8().pixels().map(|p| p.0).collect()
}
#[test]
fn blp_con_paleta() {
    let paleta: Vec<u8> = (0..=255u8).flat_map(|i| [i, 2 * (i % 100), 255 - i, 0]).collect();
    for (bits, cola, opaco) in [(0, vec![], [255; 6]), (8, vec![0, 50, 100, 150, 200, 250], [0, 50, 100, 150, 200, 250]), (4, vec![0xF0, 0x21, 0x43], [0, 255, 17, 34, 51, 68]), (1, vec![0b101001], [255, 0, 0, 255, 0, 255])] {
        let b = [blp1(1, bits, 3, 2, 1180, 6), paleta.clone(), vec![0, 1, 2, 3, 4, 255], cola].concat();
        let r = interpretar(&b).unwrap();
        assert_eq!((r.formato, r.dato("ancho"), r.dato("contenido")), ("BLP1", Some("3"), Some("paleta de 256 colores")));
        let p = puntos(&r);
        assert_eq!((p[1], p[5]), ([254, 2, 1, opaco[1]], [0, 110, 255, opaco[5]]));
        assert_eq!(p.iter().map(|p| p[3]).collect::<Vec<_>>(), opaco);
        assert!(interpretar(&b[..b.len() - 1]).is_err());
    }
}
/// Un JPEG de cuatro canales de 8×8 de un solo color: solo el coeficiente continuo de cada uno.
#[test]
fn blp_con_jpeg() {
    let mut j = vec![0xff, 0xd8, 0xff, 0xdb, 0, 67, 0];
    j.extend([8; 64]);
    j.extend([0xff, 0xc0, 0, 20, 8, 0, 8, 0, 8, 4, 1, 0x11, 0, 2, 0x11, 0, 3, 0x11, 0, 4, 0x11, 0]);
    // Continua: tres bits por categoría (0, 5, 6 y 7). Alterna: un solo código, el de final.
    j.extend([0xff, 0xc4, 0, 23, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 7]);
    j.extend([0xff, 0xc4, 0, 20, 0x10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    j.extend([0xff, 0xda, 0, 14, 4, 1, 0, 2, 0, 3, 0, 4, 0, 0, 63, 0]);
    // Valores 100, -100, 0 y 50 sobre 128, con el paso 8/8 de una imagen lisa.
    let bits = ["011", "1100100", "0", "011", "0011011", "0", "000", "0", "010", "110010", "0"].concat();
    let bits = format!("{bits}{}", "1".repeat(bits.len().next_multiple_of(8) - bits.len()));
    let datos: Vec<u8> = bits.as_bytes().chunks(8).map(|c| c.iter().fold(0, |a, x| a << 1 | (x - b'0'))).collect();
    let cola = [datos, vec![0xff, 0xd9]].concat();
    for (bits, opaco) in [(8, 178), (0, 255)] {
        let pos = 160 + j.len() as u32;
        let b = [blp1(0, bits, 8, 8, pos, cola.len() as u32), numeros(&[j.len() as u32]), j.clone(), cola.clone()].concat();
        // Azul 228, verde 28, rojo 128.
        assert!(puntos(&interpretar(&b).unwrap()).iter().all(|p| *p == [128, 28, 228, opaco]), "{:?}", puntos(&interpretar(&b).unwrap())[0]);
        for i in 0..b.len() {
            let _ = interpretar(&b[..i]);
            for x in [0, 0x55, 0xff] {
                let mut d = b.clone();
                d[i] = x;
                let _ = interpretar(&d);
            }
        }
    }
}
#[test]
fn blp2_y_blp0() {
    let b2 = |c: [u8; 4], d: &[u8]| {
        let mut b = [&b"BLP2\x01\0\0\0"[..], &c, &numeros(&[4, 4, 148])].concat();
        b.resize(84, 0);
        b.extend(numeros(&[d.len() as u32]));
        b.resize(148, 0);
        [&b[..], d].concat()
    };
    // Bloque de un solo color: rojo puro en 565.
    let bc1 = [0, 0xf8, 0, 0xf8, 0, 0, 0, 0];
    assert_eq!(puntos(&interpretar(&b2([2, 0, 0, 0], &bc1)).unwrap())[5], [255, 0, 0, 255]);
    let bc3 = [&[100u8, 100, 0, 0, 0, 0, 0, 0][..], &bc1].concat();
    assert_eq!(puntos(&interpretar(&b2([2, 8, 7, 0], &bc3)).unwrap())[5], [255, 0, 0, 100]);
    assert_eq!(puntos(&interpretar(&b2([3, 8, 0, 0], &[1, 2, 3, 4].repeat(16))).unwrap())[5], [3, 2, 1, 4]);
    let r = interpretar(&[&b"BLP0"[..], &numeros(&[0, 0, 8, 8, 5, 1])].concat()).unwrap();
    assert!(r.abiertos.is_empty() && r.notas[0].contains(".b00"));
}
#[test]
fn mdx_descrito() {
    let bloque = |m: &[u8], d: Vec<u8>| [m, &numeros(&[d.len() as u32]), &d].concat();
    let fijo = |t: &str, n: usize| { let mut v = t.as_bytes().to_vec(); v.resize(n, 0); v };
    let geometria = [&b"VRTX"[..], &numeros(&[3]), &[0; 36], b"NRMS", &numeros(&[3]), &[0; 36], b"PTYP", &numeros(&[1, 4]), b"PCNT", &numeros(&[1, 3]), b"PVTX", &numeros(&[3]), &[0; 6]].concat();
    let geometria = [numeros(&[geometria.len() as u32 + 4]), geometria].concat();
    let hueso = [numeros(&[96]), fijo("Hueso", 92), vec![0; 8]].concat();
    let b = [
        b"MDLX".to_vec(),
        bloque(b"VERS", numeros(&[800])),
        bloque(b"MODL", fijo("Torre", 372)),
        bloque(b"SEQS", [fijo("Caminar", 80), numeros(&[100, 1600]), vec![0; 44]].concat()),
        bloque(b"TEXS", [numeros(&[0]), fijo("Texturas\\piedra.blp", 264), numeros(&[1]), vec![0; 264]].concat()),
        bloque(b"GEOS", [geometria.clone(), geometria].concat()),
        bloque(b"BONE", [hueso.clone(), hueso].concat()),
    ].concat();
    let r = interpretar(&b).unwrap();
    assert_eq!((r.formato, r.clase), ("Modelo MDX de Warcraft III", Clase::Malla));
    for (k, v) in [("versión", "800"), ("nombre", "Torre"), ("animaciones", "1: Caminar (0:00:01.500)"), ("texturas", "Texturas\\piedra.blp, la que ponga el juego (1)"), ("partes", "2"), ("vértices", "6"), ("triángulos", "2"), ("huesos", "2")] {
        assert_eq!(r.dato(k), Some(v), "{k}");
    }
    assert!(r.notas[0].contains("solo se describe"));
    for i in 0..b.len() {
        let _ = interpretar(&b[..i]);
        let mut d = b.clone();
        d[i] = 0xff;
        let _ = interpretar(&d);
    }
}
