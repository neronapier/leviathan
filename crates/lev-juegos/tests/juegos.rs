//! Pruebas con archivos propios y con muestras MIT pequeñas (tests/datos/LICENCIAS.txt).
use lev_juegos::renpy::{guion, pickle::Pickle};
use lev_juegos::{Extraido, Informe, Memoria, Motor, detectar, extraer};
use std::sync::atomic::{AtomicUsize, Ordering};

const PAK_V5: &[u8] = include_bytes!("datos/pack_v5_compress.pak");
const PAK_V8: &[u8] = include_bytes!("datos/pack_v8a_compress.pak");
const PAK_V11: &[u8] = include_bytes!("datos/pack_v11_compress.pak");
const PAK_CIFRADO: &[u8] = include_bytes!("datos/pack_v11_encrypt.pak");
const PAK_INDICE: &[u8] = include_bytes!("datos/pack_v11_encryptindex.pak");
const GDC3: &[u8] = include_bytes!("datos/rota.gdc");
const GDC4: &[u8] = include_bytes!("datos/pixelorama0.gdc");
const ESCENA: &[u8] = include_bytes!("datos/pixelorama_escena0.scn");
const RPYC8: &[u8] = include_bytes!("datos/r8.rpyc");
const RPYC7: &[u8] = include_bytes!("datos/r7.rpyc");

fn abre(v: Vec<(&str, Vec<u8>)>) -> (Vec<Extraido>, Informe) {
    let mut s = vec![];
    let i = extraer(&Memoria::nueva(v.into_iter().map(|(n, d)| (n.to_string(), d))), &mut |x| s.push(x));
    (s, i)
}
fn dato<'a>(v: &'a [Extraido], r: &str) -> &'a [u8] {
    &v.iter().find(|x| x.ruta == r).unwrap_or_else(|| panic!("falta {r}: {:?}", v.iter().map(|x| &x.ruta).collect::<Vec<_>>())).datos
}
fn dice(i: &Informe, t: &str) -> bool {
    i.notas.iter().any(|n| n.contains(t))
}
/// Líneas con contenido, sin comentarios ni espacios interiores: conserva la sangría.
fn lineas(t: &str) -> Vec<String> {
    t.replace('\r', "").trim_start_matches('\u{feff}').lines().filter(|l| !l.trim().is_empty() && !l.trim().starts_with('#')).map(|l| {
        let k = l.len() - l.trim_start().len();
        l[..k].to_string() + &l.split_whitespace().collect::<String>()
    }).collect()
}

// ------------------------------------------------------------------ constructores

#[derive(Default)]
struct B(Vec<u8>);
impl B {
    fn u32(mut self, x: u32) -> Self { self.0.extend(x.to_le_bytes()); self }
    fn u64(mut self, x: u64) -> Self { self.0.extend(x.to_le_bytes()); self }
    fn b(mut self, x: &[u8]) -> Self { self.0.extend(x); self }
    fn cero(mut self, n: usize) -> Self { self.0.extend(vec![0; n]); self }
}
fn pck(formato: u32, archivos: &[(&str, &[u8], u32)], marcas: u32) -> Vec<u8> {
    let godot = if formato == 1 { 3 } else { 4 };
    let mut b = B::default().b(b"GDPC").u32(formato).u32(godot).u32(2).u32(1);
    let mut dir = B::default().u32(archivos.len() as u32);
    let ficha = |n: &str| 4 + n.len() + 32 + if formato > 1 { 4 } else { 0 };
    let cab = if formato == 1 { 84 } else if formato == 2 { 96 } else { 104 };
    let base = cab + 4 + archivos.iter().map(|x| ficha(x.0)).sum::<usize>();
    let mut pos = if formato == 1 { base } else { 0 };
    for (n, d, m) in archivos {
        dir = dir.u32(n.len() as u32).b(n.as_bytes()).u64(pos as u64).u64(d.len() as u64).cero(16);
        if formato > 1 {
            dir = dir.u32(*m);
        }
        pos += d.len();
    }
    b = match formato {
        1 => b.cero(64),
        2 => b.u32(marcas).u64(base as u64).cero(64),
        _ => b.u32(marcas | 2).u64(base as u64).u64(cab as u64).cero(64),
    };
    let mut b = b.b(&dir.0);
    for x in archivos {
        b = b.b(x.1);
    }
    b.0
}
fn zlib(d: &[u8]) -> Vec<u8> {
    use std::io::Write;
    let mut z = flate2::write::ZlibEncoder::new(vec![], Default::default());
    z.write_all(d).unwrap();
    z.finish().unwrap()
}
fn rpa(cabecera: &str, clave: u64, archivos: &[(&str, &[u8])]) -> Vec<u8> {
    let largo = cabecera.replace("{}", &"0".repeat(16)).len();
    let mut cuerpo: Vec<u8> = vec![];
    let mut p = b"\x80\x02}(".to_vec();
    for (n, d) in archivos {
        // Los cuatro primeros bytes van en el índice, como admite el formato.
        let (a, r) = d.split_at(4.min(d.len()));
        let ent = |x: u64| [&[0x8a, 8][..], &x.to_le_bytes()].concat();
        p.extend(B::default().b(b"X").u32(n.len() as u32).b(n.as_bytes()).b(b"](").b(&ent((largo + cuerpo.len()) as u64 ^ clave)).b(&ent(d.len() as u64 ^ clave)).b(b"C").b(&[a.len() as u8]).b(a).b(b"\x87e").0);
        cuerpo.extend(r);
    }
    // Las tripletas se cierran con TUPLE3 y la lista con APPENDS.
    p.extend(b"u.");
    let mut v = cabecera.replace("{}", &format!("{:016x}", largo + cuerpo.len())).into_bytes();
    v.extend(cuerpo);
    v.extend(zlib(&p));
    v
}
/// SerializedFile de formato 22 (Unity 2021.3) sin descripción de campos, con un TextAsset.
fn serie(texto: &[u8]) -> Vec<u8> {
    let al = |v: &mut Vec<u8>, n: usize| v.resize(v.len().next_multiple_of(n), 0);
    let mut o = B::default().u32(7).b(b"notas/x").0;
    al(&mut o, 4);
    o.extend(B::default().u32(texto.len() as u32).b(texto).0);
    let mut m = B::default().b(b"2021.3.30f1\0").u32(19).b(&[0]).u32(1).u32(49).b(&[0]).b(&[0xff, 0xff]).cero(16).u32(1).0;
    // La cabecera mide 48 bytes y la alineación cuenta desde el principio del archivo.
    al(&mut m, 4);
    m.extend(B::default().u64(1).u64(0).u32(o.len() as u32).u32(0).u32(0).u32(0).u32(0).b(&[0]).0);
    let datos = (48 + m.len()).next_multiple_of(16);
    let total = datos + o.len();
    let mut v = B::default().cero(8).b(&22u32.to_be_bytes()).cero(4).b(&[0; 4]).b(&(m.len() as u32).to_be_bytes()).b(&(total as u64).to_be_bytes()).b(&(datos as u64).to_be_bytes()).cero(8).b(&m).0;
    v.resize(datos, 0);
    v.extend(o);
    v
}
fn unityfs(nodo: &str, d: &[u8], marcas_bloque: u16) -> Vec<u8> {
    let c = lz4_flex::block::compress(d);
    let be = |x: u32| x.to_be_bytes();
    let info = B::default().cero(16).b(&be(1)).b(&be(d.len() as u32)).b(&be(c.len() as u32)).b(&(3 | marcas_bloque).to_be_bytes()).b(&be(1)).cero(8).b(&(d.len() as u64).to_be_bytes()).b(&be(4)).b(nodo.as_bytes()).b(&[0]).0;
    let cab = B::default().b(b"UnityFS\0").b(&be(6)).b(b"5.x.x\x002021.3.30f1\0").0;
    let total = cab.len() + 20 + info.len() + c.len();
    B(cab).b(&(total as u64).to_be_bytes()).b(&be(info.len() as u32)).b(&be(info.len() as u32)).b(&be(0x40)).b(&info).b(&c).0
}
fn gamemaker() -> Vec<u8> {
    // La sección de textos va detrás de GEN8 y se cita por posición.
    let gen8 = 8 + 8;
    let n_gen8 = 4 + 20 + 16 + 4 + 16;
    let strg = gen8 + n_gen8 + 8;
    let texto = strg + 4 + 4 + 4;
    let png = include_bytes!("datos/pixelorama_escena0.tscn");
    let g = B::default().b(&[0, 17, 0, 0]).cero(36).u32(texto as u32).u32(2).u32(3).u32(1).u32(0).0;
    let s = B::default().u32(1).u32(texto as u32 - 4).u32(6).b(b"Prueba\0").0;
    let audo = strg + s.len() + 8;
    let a = B::default().u32(1).u32(audo as u32 + 8).u32(png.len() as u32 + 4).b(b"RIFF").b(png).0;
    let mut v = vec![];
    for (n, d) in [(b"GEN8", g), (b"STRG", s), (b"AUDO", a)] {
        v.extend(B::default().b(n).u32(d.len() as u32).b(&d).0);
    }
    B::default().b(b"FORM").u32(v.len() as u32).b(&v).0
}

// ------------------------------------------------------------------ Godot

#[test]
fn guiones_de_godot_iguales_a_su_fuente() {
    for (c, f) in [(GDC3, include_str!("datos/rota.gd")), (GDC4, include_str!("datos/pixelorama0.gd"))] {
        assert_eq!(lineas(&lev_juegos::godot::guion::fuente(c).unwrap()), lineas(f));
    }
}
#[test]
fn escena_de_godot_igual_a_la_original() {
    let t = lev_juegos::godot::escena::texto(ESCENA).unwrap();
    assert!(t.escena);
    let sin = |t: &str| lineas(t).into_iter().filter(|l| !l.starts_with("[gd_scene")).collect::<Vec<_>>();
    assert_eq!(sin(&t.texto), sin(include_str!("datos/pixelorama_escena0.tscn")));
}
#[test]
fn paquetes_de_godot() {
    for f in 1..=4 {
        let gdc = if f == 1 { GDC3 } else { GDC4 };
        let mut v = pck(f, &[("res://a/uno.txt", b"hola", 0), ("res://../../fuera.txt", b"x", 0), ("res://b.gdc", gdc, 0)], 0);
        if f == 4 {
            // Pegado al final de un ejecutable.
            let n = v.len() as u64;
            v = [b"\x7fELF relleno".to_vec(), v, n.to_le_bytes().to_vec(), b"GDPC".to_vec()].concat();
        }
        let (s, i) = abre(vec![("juego.pck", v)]);
        assert_eq!(dato(&s, "juego.pck/a/uno.txt"), b"hola", "formato {f}");
        assert!(!dato(&s, "juego.pck/b.gd").is_empty());
        assert!(s.iter().all(|x| !x.ruta.split('/').any(|c| c == "..")));
        assert_eq!(i.notas, Vec::<String>::new());
    }
}
#[test]
fn proyecto_de_godot_sin_empaquetar() {
    let v = vec![("assets/project.binary", B::default().b(b"ECFG").u32(0).0), ("assets/a.gdc", GDC4.to_vec()), ("assets/b.tscn.remap", b"[remap]\n\npath=\"res://.godot/exported/1/b.scn\"\n".to_vec()), ("assets/.godot/exported/1/b.scn", ESCENA.to_vec())];
    let (s, i) = abre(v);
    assert_eq!(i.notas, Vec::<String>::new());
    let rutas: Vec<_> = s.iter().map(|x| &*x.ruta).collect();
    assert_eq!(rutas, ["assets/b.tscn", "assets/a.gd", "assets/project.godot"]);
}
#[test]
fn cifrado_de_godot_se_dice_y_no_se_abre() {
    let v = pck(2, &[("res://a.gdc", b"0123456789", 1), ("res://b.txt", b"libre", 0)], 0);
    let a = Memoria::nueva([("j.pck".to_string(), v.clone())]);
    assert!(detectar(&a)[0].cifrado[0].contains("1 archivos cifrados"));
    let (s, i) = abre(vec![("j.pck", v)]);
    assert_eq!(s.len(), 1);
    assert!(dice(&i, "1 archivos cifrados"));
    let (s, i) = abre(vec![("j.pck", pck(2, &[("res://a", b"x", 0)], 1))]);
    assert!(s.is_empty() && dice(&i, "está cifrado"));
}

// ------------------------------------------------------------------ Ren'Py

#[test]
fn guiones_de_renpy_iguales_a_su_fuente() {
    for (c, f) in [(RPYC8, include_str!("datos/r8.rpy")), (RPYC7, include_str!("datos/r7.rpy"))] {
        let g = guion::fuente(c).unwrap();
        assert_eq!(lineas(&g.texto), lineas(f));
        assert!(g.notas.is_empty());
    }
}
#[test]
fn archivos_rpa() {
    let a: &[(&str, &[u8])] = &[("img/a.png", b"contenido"), ("../../b.txt", b"b"), ("game/s.rpyc", RPYC8)];
    for (cab, k) in [("RPA-3.0 {} deadbeef\n", 0xdead_beef), ("RPA-2.0 {}\n", 0)] {
        let (s, i) = abre(vec![("archive.rpa", rpa(cab, k, a))]);
        assert_eq!(i.notas, Vec::<String>::new());
        assert_eq!(dato(&s, "archive.rpa/img/a.png"), b"contenido");
        assert_eq!(dato(&s, "archive.rpa/game/s.rpyc"), RPYC8);
        assert!(!dato(&s, "archive.rpa/game/s.rpy").is_empty());
        assert!(s.iter().all(|x| !x.ruta.contains("../")));
    }
    let (s, i) = abre(vec![("x.rpa", b"ZiX-12B\0otra cosa".to_vec())]);
    assert!(s.is_empty() && dice(&i, "no se abre"));
}
#[test]
fn pickle_hostil_no_ejecuta_ni_crece() {
    // Llamada a una función del sistema: solo queda anotada.
    let p = Pickle::leer(b"cos\nsystem\n(S'touch /tmp/no-debe-existir'\ntR.").unwrap();
    assert_eq!(p.clase(p.raiz), "os.system");
    assert!(!std::path::Path::new("/tmp/no-debe-existir").exists());
    // Una lista que se contiene a sí misma y otras que se citan muchas veces.
    let mut b = b"\x80\x02}](crenpy.ast\nPython\n)\x81q\x00e\x86.".to_vec();
    assert!(Pickle::leer(&b).is_ok());
    b = b"\x80\x02}q\x00]q\x01".to_vec();
    for k in 1..60u8 {
        b.extend([b']', b'q', k + 1, b'(']);
        b.extend([b'h', k].repeat(20));
        b.push(b'e');
    }
    b.extend(b"\x86.");
    let d = zlib(&b);
    let mut v = b"RENPY RPC2".to_vec();
    v.extend(B::default().u32(1).u32(34).u32(d.len() as u32).cero(12).b(&d).0);
    let t = std::time::Instant::now();
    _ = guion::fuente(&v);
    let menu = |raiz: &[u8]| {
        let d = zlib(raiz);
        guion::fuente(&[b"RENPY RPC2".to_vec(), B::default().u32(1).u32(34).u32(d.len() as u32).cero(12).b(&d).0].concat())
    };
    // Un `while` cuyo bloque es él mismo.
    let r = menu(b"\x80\x02}]q\x05crenpy.ast\nWhile\n)\x81q\x01}(U\x05blockh\x05U\x0alinenumberK\x01ubh\x01a\x86.");
    assert!(r.is_err() || r.is_ok_and(|f| f.texto.len() < 1 << 20));
    assert!(t.elapsed().as_secs() < 20);
}

// ------------------------------------------------------------------ Unreal, Unity, GameMaker, RPG Maker

#[test]
fn paquetes_de_unreal() {
    for v in [PAK_V5, PAK_V8, PAK_V11] {
        let (s, i) = abre(vec![("j.pak", v.to_vec())]);
        assert_eq!(dato(&s, "j.pak/mount/point/root/test.txt"), include_bytes!("datos/pak_test.txt"));
        assert_eq!(dato(&s, "j.pak/mount/point/root/zeros.bin"), [0; 2048]);
        assert_eq!((s.len(), i.notas.len()), (5, 0));
    }
    let (s, i) = abre(vec![("j.pak", PAK_CIFRADO.to_vec())]);
    assert!(s.len() == 1 && dice(&i, "4 archivos cifrados"));
    assert!(String::from_utf8_lossy(&s[0].datos).contains("test.png,10257,,sí"));
    let (s, i) = abre(vec![("j.pak", PAK_INDICE.to_vec())]);
    assert!(s.is_empty() && dice(&i, "índice está cifrado"));
}
#[test]
fn unity_serie_y_paquete() {
    let d = serie("¡Hola!\n".as_bytes());
    let (s, i) = abre(vec![("Juego_Data/globalgamemanagers", d.clone()), ("StreamingAssets/uno.bundle", unityfs("CAB-1", &d, 0))]);
    assert_eq!(i.notas, Vec::<String>::new());
    assert_eq!(dato(&s, "Juego_Data/globalgamemanagers/TextAsset/notas_x.txt"), "¡Hola!\n".as_bytes());
    assert_eq!(dato(&s, "StreamingAssets/uno.bundle/CAB-1/TextAsset/notas_x.txt"), "¡Hola!\n".as_bytes());
    // La marca de la edición china: bloques cifrados.
    let (s, i) = abre(vec![("uno.bundle", unityfs("CAB-1", &d, 0x100))]);
    assert!(s.is_empty() && dice(&i, "cifrado"), "{i:?}");
}
#[test]
fn metadatos_de_il2cpp_alterados() {
    let a = Memoria::nueva([("Juego_Data/globalgamemanagers".to_string(), serie(b"x")), ("Juego_Data/il2cpp_data/Metadata/global-metadata.dat".to_string(), vec![0x5a; 4096]), ("GameAssembly.dll".to_string(), b"MZ".to_vec())]);
    let d = &detectar(&a)[0];
    assert_eq!((d.motor, d.variante, &*d.version), (Motor::Unity, Some("IL2CPP"), "2021.3.30f1"));
    assert!(d.cifrado[0].contains("cifrados o alterados"));
    let i = extraer(&a, &mut |_| {});
    assert!(dice(&i, "global-metadata.dat"));
}
#[test]
fn datos_de_gamemaker() {
    let v = gamemaker();
    let d = &detectar(&Memoria::nueva([("data.win".to_string(), v.clone())]))[0];
    assert_eq!((d.motor, &*d.version), (Motor::GameMaker, "2.3.1.0"));
    let (s, _) = abre(vec![("data.win", v)]);
    assert_eq!(dato(&s, "data.win/textos.csv"), b"indice,texto\n0,Prueba\n");
    assert!(dato(&s, "data.win/sonidos/0.wav").starts_with(b"RIFF[gd_scene"));
}
#[test]
fn deteccion_por_contenido() {
    let uno = |n: &str, d: &[u8]| detectar(&Memoria::nueva([(n.to_string(), d.to_vec())]));
    // El nombre solo no basta.
    for n in ["UnityPlayer.dll", "juego.pck", "data.win", "a.pak", "global-metadata.dat", "rpg_core.js", "x.rpa"] {
        assert!(uno(n, b"nada que ver con un juego").is_empty(), "{n}");
    }
    assert_eq!(uno("sin_nombre", RPYC8)[0].motor, Motor::RenPy);
    let r = &uno("js/rpg_core.js", b"Utils.RPGMAKER_VERSION = \"1.6.2\";")[0];
    assert_eq!((r.motor, &*r.version), (Motor::RpgMaker, "MV 1.6.2"));
    let r = &uno("Game.rgss3a", b"RGSSAD\0\x03datos")[0];
    assert_eq!((&*r.version, r.cifrado.len()), ("VX Ace", 1));
}

// ------------------------------------------------------------------ archivos dañados

/// Una cabecera cortada en cualquier punto no hace fallar la detección.
#[test]
fn deteccion_de_cabeceras_cortadas() {
    let firmas: [&[u8]; 14] = [b"\xc1\x83\x2a\x9e", b"-==--==--==--==-", b"VBSP\x14\0\0\0", b"VTF\0\x07\0\0\0", b"IDST\x30\0\0\0", b"GMAD", b"\x34\x12\xaa\x55", b"CCZ!", b"CrCh", b"CryXmlB\0", b"RGSSAD\0", b"UnityFS\0", b"GDPC", b"FORM"];
    for f in firmas {
        for n in 1..120 {
            let mut b = f.to_vec();
            b.resize(n, 0xff);
            for r in ["a", "a.pak", "Game.rgss3a", "level0", "data.win", "gameinfo.txt", "a.cryproject", "libcocos2d.so"] {
                detectar(&Memoria::nueva([(r.to_string(), b.clone())]));
            }
        }
    }
}

fn muestras() -> Vec<(&'static str, Vec<u8>)> {
    vec![
        ("a.pck", pck(1, &[("res://a.gdc", GDC3, 0), ("res://a.gd.remap", b"[remap]\n\npath=\"res://a.gdc\"\n", 0)], 0)),
        ("b.pck", pck(4, &[("res://a.gdc", GDC4, 0), ("res://b.scn", ESCENA, 0)], 0)),
        ("a.rpyc", RPYC8.to_vec()),
        ("b.rpyc", RPYC7.to_vec()),
        ("a.rpa", rpa("RPA-3.0 {} 0badf00d\n", 0x0bad_f00d, &[("a", b"contenido")])),
        ("a.pak", PAK_V5.to_vec()),
        ("b.pak", PAK_V11.to_vec()),
        ("globalgamemanagers", serie(b"texto")),
        ("a.bundle", unityfs("CAB-1", &serie(b"texto"), 0)),
        ("data.win", gamemaker()),
    ]
}
#[test]
fn danados_sin_panic_ni_cuelgue() {
    static PANICOS: AtomicUsize = AtomicUsize::new(0);
    std::panic::set_hook(Box::new(|i| {
        eprintln!("{i}");
        PANICOS.fetch_add(1, Ordering::Relaxed);
    }));
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut n = |t: usize| {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        (s % t.max(1) as u64) as usize
    };
    for (nombre, b) in muestras() {
        // El contenido comprimido se altera también por dentro.
        let interior = nombre.ends_with(".rpyc").then(|| {
            use std::io::Read;
            let (i, l) = (u32::from_le_bytes(b[14..18].try_into().unwrap()) as usize, u32::from_le_bytes(b[18..22].try_into().unwrap()) as usize);
            let mut d = vec![];
            flate2::read::ZlibDecoder::new(&b[i..i + l]).read_to_end(&mut d).unwrap();
            d
        });
        for k in 0..250 {
            let dentro = interior.as_ref().filter(|_| k % 2 == 0);
            let mut v = dentro.unwrap_or(&b).clone();
            if n(4) == 0 {
                v.truncate(n(v.len() + 1));
            }
            for _ in 0..1 + n(6) {
                let z = if n(2) == 0 { v.len().min(400) } else { v.len() };
                if z < 4 {
                    break;
                }
                let i = n(z - 3);
                match n(4) {
                    0 => v[i] = n(256) as u8,
                    1 => v[i..i + 4].fill(255),
                    2 => v[i..i + 4].fill(0),
                    _ => v[i] ^= 1 << n(8),
                }
            }
            if dentro.is_some() {
                let d = zlib(&v);
                v = [b"RENPY RPC2".to_vec(), B::default().u32(1).u32(34).u32(d.len() as u32).cero(12).b(&d).0].concat();
            }
            let t = std::time::Instant::now();
            let a = Memoria::nueva([(nombre.to_string(), v)]);
            detectar(&a);
            extraer(&a, &mut |x| assert!(!x.ruta.starts_with('/') && !x.ruta.split('/').any(|c| c == ".." || c.is_empty())));
            assert!(t.elapsed().as_secs() < 10, "{nombre} tarda demasiado");
        }
    }
    _ = std::panic::take_hook();
    assert_eq!(PANICOS.load(Ordering::Relaxed), 0);
}
#[test]
fn salida_determinista() {
    let v = || muestras();
    assert_eq!(abre(v()), abre(v()));
}
/// LEV_JUEGOS_CORPUS=carpeta[:carpeta…]: abre juegos reales dos veces y exige el mismo resultado.
#[test]
#[ignore]
fn corpus() {
    for c in std::env::var("LEV_JUEGOS_CORPUS").expect("falta LEV_JUEGOS_CORPUS").split(':') {
        let a = lev_juegos::Carpeta::abrir(std::path::Path::new(c)).unwrap();
        let pasa = || {
            use std::hash::{DefaultHasher, Hash, Hasher};
            let (mut n, mut b, mut h) = (0, 0, DefaultHasher::new());
            let i = extraer(&a, &mut |x| {
                n += 1;
                b += x.datos.len();
                (x.ruta, x.datos).hash(&mut h);
            });
            (n, b, h.finish(), i)
        };
        let (x, y) = (pasa(), pasa());
        assert_eq!(x, y, "{c}");
        println!("{c}: {:?} {} archivos, {} bytes, {} notas, {:016x}", detectar(&a).iter().map(|d| (d.motor, d.version.clone(), d.variante)).collect::<Vec<_>>(), x.0, x.1, x.3.notas.len(), x.2);
        assert!(x.0 > 0);
    }
}
