//! Archivos cifrados con la aplicación entera: se abren con la clave del usuario, y la clave no aparece en nada de lo que se escribe.
//! Los archivos se hacen aquí, con 7z y openssl.
use lev_paquetes::clave::DUDOSO;
use base64::Engine;
use eframe::egui::{Event, Key, accesskit::Role};
use egui_kittest::{Harness, kittest::{NodeT, Queryable}};
use leviathan::gui::{App, tema};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const CLAVE: &str = "Zorzal-del-puente_8316";
const MALA: &str = "Mirlo-de-la-torre_2750";

fn haz(d: &Path, orden: &str, args: &[&str]) {
    let o = Command::new(orden).current_dir(d).args(args).stdin(Stdio::null()).output().unwrap_or_else(|e| panic!("hace falta {orden}: {e}"));
    assert!(o.status.success(), "{orden}: {}", String::from_utf8_lossy(&o.stderr));
}
/// Un programa pequeño metido en cada formato.
fn carpeta() -> tempfile::TempDir {
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let c = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/persistencia/cuentas.c");
    haz(d.path(), "gcc", &["-O2", "-w", "-o", "cuentas", c.to_str().unwrap()]);
    let p = format!("-p{CLAVE}");
    haz(d.path(), "7z", &["a", "-tzip", "-mem=AES256", &p, "aes.zip", "cuentas"]);
    haz(d.path(), "7z", &["a", "-tzip", "-mem=ZipCrypto", &p, "clasico.zip", "cuentas"]);
    haz(d.path(), "7z", &["a", "-mhe=on", &p, "lista.7z", "cuentas"]);
    let k = format!("pass:{CLAVE}");
    haz(d.path(), "openssl", &["enc", "-aes-256-cbc", "-pbkdf2", "-in", "cuentas", "-out", "suelto.enc", "-pass", &k]);
    haz(d.path(), "openssl", &["enc", "-aes-192-ctr", "-pbkdf2", "-iter", "777", "-md", "sha512", "-in", "cuentas", "-out", "raro.enc", "-pass", &k]);
    d
}
/// Las formas en las que podría haberse colado.
fn formas(c: &str) -> Vec<Vec<u8>> {
    let b = c.as_bytes();
    let hexa = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let resumen = <sha2::Sha256 as sha2::Digest>::digest(b).to_vec();
    let u16le: Vec<u8> = c.encode_utf16().flat_map(u16::to_le_bytes).collect();
    let e = base64::engine::general_purpose::STANDARD_NO_PAD;
    vec![b.to_vec(), u16le, hexa(b).into_bytes(), hexa(b).to_uppercase().into_bytes(), e.encode(b).into_bytes(), hexa(&resumen).into_bytes(), e.encode(&resumen).into_bytes(), resumen]
}
fn limpio(que: &str, b: &[u8]) {
    for c in [CLAVE, MALA] {
        for (i, f) in formas(c).iter().enumerate() { assert!(!b.windows(f.len()).any(|w| w == f), "la clave está en {que}, forma {i}") }
    }
}
/// Los trozos comprimidos de lo que guarda Leviathan, abiertos.
fn abierto(b: &[u8]) -> Option<Vec<u8>> {
    const CABECERA: usize = 84;
    let (mut r, mut v) = (b.get(CABECERA + 8..)?, vec![]);
    while !r.is_empty() {
        let n = u32::from_le_bytes(r.get(..4)?.try_into().ok()?) as usize;
        ruzstd::decoding::StreamingDecoder::new(r.get(4..4 + n)?).ok()?.read_to_end(&mut v).ok()?;
        r = &r[4 + n..];
    }
    Some(v)
}
/// Mira todos los archivos de una carpeta, también por dentro. Devuelve cuántos y cuántos comprimidos.
fn registrar(d: &Path) -> (usize, usize) {
    let (mut n, mut dentro) = (0, 0);
    for e in std::fs::read_dir(d).unwrap().flatten() {
        let p = e.path();
        limpio("un nombre de archivo", p.as_os_str().as_encoded_bytes());
        if p.is_dir() { let (a, b) = registrar(&p); (n, dentro) = (n + a, dentro + b); continue }
        let b = std::fs::read(&p).unwrap();
        limpio(&p.display().to_string(), &b);
        n += 1;
        if p.extension().is_some_and(|x| x == "lev") {
            let v = abierto(&b).unwrap_or_else(|| panic!("no se sabe leer {}", p.display()));
            assert!(v.len() > 100);
            limpio(&format!("{} por dentro", p.display()), &v);
            dentro += 1;
        }
    }
    (n, dentro)
}
fn lev(args: &[&str], entrada: Option<&str>, variable: Option<&str>) -> Output {
    let mut c = Command::new(env!("CARGO_BIN_EXE_leviathan"));
    c.args(args).env_remove("LEVIATHAN_CLAVE").env("RUST_BACKTRACE", "1").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    if let Some(v) = variable { c.env("LEVIATHAN_CLAVE", v); }
    let mut h = c.spawn().unwrap();
    // Si no la lee, puede haber terminado ya.
    let _ = h.stdin.take().unwrap().write_all(entrada.unwrap_or("").as_bytes());
    let o = h.wait_with_output().unwrap();
    limpio("la salida", &o.stdout);
    limpio("los errores", &o.stderr);
    o
}
fn texto(o: &Output) -> String { format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)) }

#[test]
fn consola_con_clave() {
    let d = carpeta();
    let ruta = |n: &str| d.path().join(n).display().to_string();
    let salida = d.path().join("salidas");
    let con = |n: &str, mas: &[&str], entrada, variable| {
        let (f, s) = (ruta(n), salida.join(n).display().to_string());
        lev(&[&["decompilar", &f, "-o", &s, "--entradas", "20", "--sin-demostrar"], mas].concat(), entrada, variable)
    };
    let linea = format!("{CLAVE}\n");
    for n in ["aes.zip", "clasico.zip", "lista.7z", "suelto.enc"] {
        let o = con(n, &[], None, None);
        assert_eq!(o.status.code(), Some(1), "{n}: {}", texto(&o));
        assert!(texto(&o).contains("hace falta su clave") && texto(&o).contains("--clave"), "{n}: {}", texto(&o));
        let o = con(n, &["--clave"], Some(MALA), None);
        // `openssl enc` no lleva comprobación: una de cada treinta claves malas da algo, y entonces se avisa.
        if n == "suelto.enc" && o.status.success() { assert!(texto(&o).contains(DUDOSO), "{n}: {}", texto(&o)) }
        else {
            assert_eq!(o.status.code(), Some(1), "{n}: {}", texto(&o));
            assert!(texto(&o).contains("la clave no es esa"), "{n}: {}", texto(&o));
        }
        let o = con(n, &["--clave"], Some(&linea), None);
        assert!(o.status.success(), "{n}: {}", texto(&o));
        assert!(texto(&o).contains("sin cifrar en"), "{n}: {}", texto(&o));
        // Ya hecho: se reabre sin pedirla.
        let o = con(n, &[], None, None);
        assert!(o.status.success(), "{n}: {}", texto(&o));
        // Repetirlo la necesita otra vez.
        let o = con(n, &["--repetir"], None, None);
        assert!(!o.status.success() && texto(&o).contains("no se guarda"), "{n}: {}", texto(&o));
        let o = con(n, &["--repetir", "--json"], None, Some(CLAVE));
        assert!(o.status.success(), "{n}: {}", texto(&o));
    }
    // Con otras opciones que las habituales hay que decirlas.
    let o = con("raro.enc", &["--clave"], Some(&linea), None);
    assert!(!o.status.success(), "{}", texto(&o));
    let o = con("raro.enc", &["--clave", "--openssl", "-aes-192-ctr -pbkdf2 -iter 777 -md sha512"], Some(&linea), None);
    assert!(o.status.success(), "{}", texto(&o));
    // Las demás órdenes, y una entrada vacía.
    let (f, s) = (ruta("aes.zip"), salida.join("otra").display().to_string());
    let o = lev(&["listar", "funciones", &f, "-o", &s, "--entradas", "20", "--sin-demostrar", "--clave"], Some(&linea), None);
    assert!(o.status.success() && texto(&o).contains("main"), "{}", texto(&o));
    let o = con("aes.zip", &["--clave"], Some(""), None);
    assert_eq!(o.status.code(), Some(2), "{}", texto(&o));

    let (n, dentro) = registrar(&salida);
    println!("{n} archivos registrados, {dentro} también por dentro");
    assert!(n > 30 && dentro >= 6, "{n} {dentro}");
}

/// Una clave mala que da algo por azar no deja guardado un resultado que tape el de la buena.
#[test]
fn una_clave_mala_que_cuela_no_tapa_la_buena() {
    let d = carpeta();
    let (f, s) = (d.path().join("suelto.enc").display().to_string(), d.path().join("cuela").display().to_string());
    let con = |clave: &str| lev(&["decompilar", &f, "-o", &s, "--entradas", "20", "--sin-demostrar", "--clave"], Some(&format!("{clave}\n")), None);
    let colada = (0..2000).map(|i| con(&format!("equivocada{i}"))).find(|o| o.status.success()).expect("ninguna ha colado");
    assert!(texto(&colada).contains(DUDOSO), "{}", texto(&colada));
    let o = con(CLAVE);
    assert!(o.status.success() && !texto(&o).contains(DUDOSO) && texto(&o).contains("funciones |"), "{}", texto(&o));
}

fn ventana(base: PathBuf, tam: [f32; 2], claro: bool) -> Harness<'static, App> {
    let mut listo = false;
    Harness::builder().with_size(tam).with_max_steps(60).wgpu().build_ui_state(
        move |ui, app: &mut App| {
            if !std::mem::replace(&mut listo, true) {
                tema::instalar(ui.ctx());
                ui.ctx().set_theme(if claro { eframe::egui::Theme::Light } else { eframe::egui::Theme::Dark });
                return;
            }
            app.pintar(ui)
        },
        App::nueva(base),
    )
}
fn esperar(h: &mut Harness<App>) {
    for _ in 0..6000 {
        h.step();
        if !h.state().ocupada() { return h.run_steps(4) }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    panic!("el análisis no terminó");
}
fn capturar(h: &mut Harness<App>, n: &str) {
    if let Some(d) = std::env::var_os("LEVIATHAN_CAPTURAS") { h.render().unwrap().save(Path::new(&d).join(format!("{n}.png"))).unwrap() }
}
/// Escribe en el campo que tiene el foco y pulsa Intro. Nada de lo que se ve puede decirlo.
fn escribir(h: &mut Harness<App>, t: &str) {
    h.event(Event::Text(t.into()));
    h.run_steps(3);
    let campo = h.get_by_role(Role::PasswordInput);
    assert_eq!(campo.accesskit_node().value().unwrap_or_default().chars().count(), t.chars().count());
    limpio("lo que se ve", format!("{:?}", h.root()).as_bytes());
}
fn intro(h: &mut Harness<App>) {
    h.key_press(Key::Enter);
    h.run_steps(3);
}

#[test]
fn ventana_con_clave() {
    let d = carpeta();
    let base = d.path().join("datos");
    let mut h = ventana(base.clone(), [1280.0, 800.0], false);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(d.path().join("aes.zip"), &ctx);
    esperar(&mut h);
    h.get_by_label("Archivo cifrado");
    assert!(h.state().error().is_none());
    capturar(&mut h, "clave");
    escribir(&mut h, MALA);
    intro(&mut h);
    esperar(&mut h);
    h.get_by_label("La clave no es esa.");
    capturar(&mut h, "clave_mala");
    escribir(&mut h, CLAVE);
    capturar(&mut h, "clave_escrita");
    h.get_by_label("Abrir").click();
    h.run_steps(3);
    esperar(&mut h);
    assert!(h.query_by_label("Archivo cifrado").is_none() && h.state().error().is_none(), "{:?}", h.state().error());
    assert!(h.state().documento().is_some());
    capturar(&mut h, "clave_abierto");

    // Una corrección repite el análisis: la clave se pide otra vez, y con ella se aplica.
    h.key_press(Key::G);
    h.run_steps(3);
    h.event(Event::Text("mezclar".into()));
    h.run_steps(3);
    intro(&mut h);
    h.run_steps(4);
    h.key_press(Key::Y);
    h.run_steps(4);
    h.event(Event::Text("int mezclar(int64_t izquierdo, int64_t derecho)".into()));
    h.run_steps(3);
    intro(&mut h);
    esperar(&mut h);
    h.get_by_label("Archivo cifrado");
    escribir(&mut h, CLAVE);
    intro(&mut h);
    esperar(&mut h);
    assert!(h.state().error().is_none(), "{:?}", h.state().error());
    assert!(h.state().codigo_visto().contains("izquierdo"), "{}", h.state().codigo_visto());

    let (n, dentro) = registrar(&base);
    println!("{n} archivos registrados, {dentro} también por dentro");
    assert!(dentro >= 1);
}

/// Un juego con una parte cifrada: se abre lo demás y se ofrece dar la clave; con ella sale todo.
#[test]
fn juego_a_medias() {
    // La clave de prueba que publica repak con sus paquetes.
    const DE_REPAK: &str = "lNJbw660IOC+kU7cnVQ1oeqrXyhk4J6UAZrCBbcnp94=";
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let datos = Path::new(env!("CARGO_MANIFEST_DIR")).join("crates/lev-juegos/tests/datos");
    std::fs::create_dir(d.path().join("Juego")).unwrap();
    std::fs::copy(datos.join("pack_v11_encryptindex.pak"), d.path().join("Juego/uno.pak")).unwrap();
    let mut h = ventana(d.path().join("datos"), [960.0, 600.0], false);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(d.path().join("Juego"), &ctx);
    esperar(&mut h);
    h.get_by_label("Tiene partes cifradas. Lo demás ya está abierto.");
    capturar(&mut h, "clave_a_medias");
    // Si no se da ahora, se puede dar luego.
    h.get_by_label("Cancelar").click();
    h.run_steps(4);
    assert!(h.query_by_label("Archivo cifrado").is_none());
    h.get_by_label("Archivo").click();
    h.run_steps(4);
    capturar(&mut h, "clave_menu");
    h.get_by_label("Dar la clave…").click();
    h.run_steps(4);
    h.get_by_label("Tiene partes cifradas. Lo demás ya está abierto.");
    assert_eq!(h.state().archivos(), 0);
    h.event(Event::Text(DE_REPAK.into()));
    h.run_steps(3);
    intro(&mut h);
    esperar(&mut h);
    assert!(h.query_by_label("Archivo cifrado").is_none() && h.state().archivos() > 0);
}

/// El de `openssl enc` pide además con qué se cifró; en la ventana más pequeña y en claro cabe todo.
#[test]
fn ventana_con_opciones() {
    let d = carpeta();
    let mut h = ventana(d.path().join("datos"), [960.0, 600.0], true);
    h.run_steps(4);
    h.state_mut().preguntar_clave(d.path().join("raro.enc"));
    h.run_steps(4);
    escribir(&mut h, CLAVE);
    capturar(&mut h, "clave_openssl_claro");
    let o = h.get_by_label("Opciones con las que se cifró, si las sabes");
    let _ = o;
    h.key_press(Key::Tab);
    h.run_steps(3);
    h.event(Event::Text("aes-192-xyz".into()));
    h.run_steps(3);
    intro(&mut h);
    capturar(&mut h, "clave_openssl_mal");
    assert!(!h.state().ocupada());
    h.get_by_label("Cancelar").click();
    h.run_steps(4);
    assert!(h.query_by_label("Archivo cifrado").is_none());
}
