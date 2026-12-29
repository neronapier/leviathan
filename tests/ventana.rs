//! Recorre la ventana sin pantalla. Con LEVIATHAN_CAPTURAS=carpeta guarda imágenes para revisarla.
#[path = "comun/fingida.rs"]
mod fingida;
use egui_kittest::{kittest::{NodeT, Queryable}, Harness};
use leviathan::gui::{tema, App};
use std::path::{Path, PathBuf};

fn capturar(h: &mut Harness<App>, n: &str) {
    if let Some(d) = std::env::var_os("LEVIATHAN_CAPTURAS") {
        h.render().unwrap().save(Path::new(&d).join(format!("{n}.png"))).unwrap();
    }
}

fn ventana(base: PathBuf, tam: [f32; 2]) -> Harness<'static, App> {
    let mut listo = false;
    Harness::builder().with_size(tam).with_max_steps(60).wgpu().build_ui_state(
        move |ui, app: &mut App| {
            if !std::mem::replace(&mut listo, true) {
                tema::instalar(ui.ctx());
                ui.ctx().set_theme(eframe::egui::Theme::Dark);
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
        if !h.state().ocupada() {
            h.run_steps(4);
            return;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    panic!("el análisis no terminó");
}

#[test]
fn inicio_sin_programas() {
    let d = tempfile::tempdir().unwrap();
    let mut h = ventana(d.path().into(), [1440.0, 900.0]);
    h.run_steps(4);
    h.get_by_label("Abrir programa");
    capturar(&mut h, "inicio");
}

#[test]
#[ignore = "necesita el corpus"]
fn recorrido_completo() {
    use eframe::egui::{Key, Modifiers};
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let mut h = ventana(d.path().into(), [1440.0, 900.0]);
    h.run_steps(4);
    let bin = Path::new(env!("CARGO_MANIFEST_DIR")).join("../corpus/bin/basico_pe_O2.exe");
    let ctx = h.ctx.clone();
    h.state_mut().analizar(bin, &ctx);
    h.run_steps(3);
    capturar(&mut h, "analizando");
    esperar(&mut h);
    capturar(&mut h, "main");
    h.key_press(Key::G);
    h.run_steps(3);
    h.event(eframe::egui::Event::Text("acumular".into()));
    h.run_steps(2);
    capturar(&mut h, "ir_a");
    h.key_press(Key::Enter);
    h.run_steps(4);
    for _ in 0..4 {
        h.key_press(Key::ArrowDown);
        h.run_steps(2);
    }
    capturar(&mut h, "acumular");
    h.get_by_label("Referencias").click();
    h.run_steps(3);
    capturar(&mut h, "referencias");
    h.key_press(Key::L);
    h.run_steps(3);
    capturar(&mut h, "renombrar");
    h.key_press(Key::Escape);
    h.run_steps(3);
    h.get_by_label("Cadenas").click();
    h.run_steps(3);
    capturar(&mut h, "cadenas");
    ctx.set_theme(eframe::egui::Theme::Light);
    h.run_steps(3);
    capturar(&mut h, "claro");
    ctx.set_theme(eframe::egui::Theme::Dark);
    h.set_size([960.0, 600.0].into());
    h.run_steps(4);
    h.key_press_modifiers(Modifiers::ALT, Key::ArrowLeft);
    h.run_steps(3);
    capturar(&mut h, "pequena");
}

#[test]
#[ignore = "necesita el corpus"]
fn proyecto_reconstruido() {
    use eframe::egui::Key;
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let mut h = ventana(d.path().into(), [1440.0, 900.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(Path::new(env!("CARGO_MANIFEST_DIR")).join("../corpus/bin/basico_elf_O0"), &ctx);
    esperar(&mut h);
    h.get_by_label("Proyecto reconstruido").click();
    h.run_steps(4);
    h.get_by_label("Conclusiones");
    capturar(&mut h, "proyecto");
    h.get_by_label_contains("principal.c").click();
    h.run_steps(4);
    for _ in 0..25 {
        h.key_press(Key::ArrowDown);
        h.run_steps(1);
    }
    h.run_steps(3);
    capturar(&mut h, "proyecto_modulo");
    // Desde una evidencia se llega al programa.
    h.get_all_by_label_contains("0x").find(|n| n.accesskit_node().label().is_some_and(|l| l.starts_with("0x"))).unwrap().click();
    h.run_steps(4);
    h.get_by_label("Desensamblado");
    capturar(&mut h, "proyecto_a_programa");
}

#[test]
fn codigo_sin_formato() {
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let f = d.path().join("volcado.bin");
    std::fs::write(&f, [0x8d, 0x47, 0x01, 0xc3]).unwrap();
    let mut h = ventana(d.path().into(), [1280.0, 800.0]);
    h.run_steps(4);
    h.state_mut().preguntar_bruto(f);
    h.run_steps(4);
    capturar(&mut h, "bruto");
    // La última de la lista se puede elegir, y se vuelve a la primera.
    for (de, a) in [("x86-64", "PowerPC de 64 bits"), ("PowerPC de 64 bits", "x86-64")] {
        h.get_by_value(de).click();
        h.run_steps(4);
        capturar(&mut h, "bruto_lista");
        h.get_by_label(a).click();
        h.run_steps(4);
    }
    h.get_by_label("Analizar").click();
    esperar(&mut h);
    h.get_by_label("Código máquina sin formato");
    capturar(&mut h, "bruto_abierto");
}

#[test]
fn corregir_una_firma() {
    use eframe::egui::{Event, Key};
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let exe = d.path().join("cuentas");
    let s = std::process::Command::new("gcc").args(["-O2", "-w", "-o"]).arg(&exe).arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/persistencia/cuentas.c")).status().expect("hace falta gcc");
    assert!(s.success());
    let mut h = ventana(d.path().join("datos"), [1280.0, 800.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(exe, &ctx);
    esperar(&mut h);
    let escribir = |h: &mut Harness<App>, tecla: Key, t: &str, foto: &str| {
        h.key_press(tecla);
        h.run_steps(3);
        capturar(h, foto);
        h.event(Event::Text(t.into()));
        h.run_steps(2);
        h.key_press(Key::Enter);
        h.run_steps(3);
    };
    escribir(&mut h, Key::G, "mezclar", "firma_ir");
    escribir(&mut h, Key::Y, "int64_t mezclar(", "firma_dialogo");
    // El error se queda en el diálogo, con lo escrito.
    h.get_by_label("Cambiar firma");
    capturar(&mut h, "firma_error");
    h.key_press(Key::Escape);
    h.run_steps(3);
    escribir(&mut h, Key::Y, "int mezclar(int64_t a, int64_t b)", "firma_otra_vez");
    esperar(&mut h);
    h.get_by_label("Lo que has corregido");
    capturar(&mut h, "firma_aplicada");
}

/// LEVIATHAN_MUESTRAS: archivos separados por «:» que se abren uno a uno.
#[test]
#[ignore = "necesita muestras y motores"]
fn otras_muestras() {
    for (i, m) in std::env::var("LEVIATHAN_MUESTRAS").unwrap_or_default().split(':').filter(|m| !m.is_empty()).enumerate() {
        let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
        let mut h = ventana(d.path().into(), [1280.0, 800.0]);
        h.run_steps(4);
        let ctx = h.ctx.clone();
        h.state_mut().analizar(m.into(), &ctx);
        esperar(&mut h);
        capturar(&mut h, &format!("muestra{i}"));
        h.key_press(eframe::egui::Key::X);
        h.run_steps(3);
        h.key_press(eframe::egui::Key::Space);
        h.run_steps(4);
        capturar(&mut h, &format!("muestra{i}_grafo"));
    }
}

#[test]
#[ignore = "necesita LEVIATHAN_PAQUETE, un paquete con recursos"]
fn recursos_de_un_paquete() {
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let mut h = ventana(d.path().into(), [1280.0, 800.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(std::env::var("LEVIATHAN_PAQUETE").unwrap().into(), &ctx);
    esperar(&mut h);
    h.get_by_label("Recursos").click();
    h.run_steps(4);
    for n in ["clientes.db", "logo.png"] {
        h.get_all_by_label_contains(n).next().unwrap().click();
        h.run_steps(4);
        capturar(&mut h, &format!("recurso_{}", &n[..4]));
    }
}

/// De una función a quien la usa, y de ahí al grafo, con ratón y con teclado; y una estructura nueva aplicada a un puntero.
#[test]
fn referencias_y_grafo() {
    use eframe::egui::{Event, Key, Modifiers};
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let exe = d.path().join("ventas");
    let s = std::process::Command::new("gcc").args(["-O1", "-w", "-o"]).arg(&exe).arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/grafo/ventas.c")).status().expect("hace falta gcc");
    assert!(s.success());
    let mut h = ventana(d.path().join("datos"), [1440.0, 900.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(exe, &ctx);
    esperar(&mut h);
    let ir = |h: &mut Harness<App>, n: &str| {
        h.key_press(Key::G);
        h.run_steps(3);
        h.event(Event::Text(n.into()));
        h.run_steps(2);
        h.key_press(Key::Enter);
        h.run_steps(4);
    };
    ir(&mut h, "informar");
    h.key_press(Key::X);
    h.run_steps(4);
    h.get_by_label_contains("main, llama");
    h.get_by_label_contains("importe, llama a");
    capturar(&mut h, "referencias");
    // Quien usa un dato, y qué hace con él.
    h.get_by_label_contains("sumar, llama a").click();
    h.run_steps(4);
    h.get_by_label_contains("total_codigos, escribe").click();
    h.run_steps(4);
    h.get_by_label_contains("sumar, escribe");
    capturar(&mut h, "referencias_dato");
    // Atrás vuelve a la función de la que se salió, con sus referencias.
    h.key_press_modifiers(Modifiers::ALT, Key::ArrowLeft);
    h.run_steps(4);
    h.get_by_label_contains("total_codigos, escribe");
    ir(&mut h, "main");
    h.key_press(Key::Space);
    h.run_steps(4);
    capturar(&mut h, "grafo");
    // Dentro del dibujo las posiciones van a su escala: con el ratón, el sitio en la pantalla se calcula.
    let sitio = h.state().escena() * h.get_by_label("Función: aplicar").rect().center();
    h.hover_at(sitio);
    h.run_steps(4);
    capturar(&mut h, "grafo_mirado");
    h.drag_at(sitio);
    h.run_steps(2);
    h.drop_at(sitio);
    h.run_steps(4);
    // Lo mismo sin ratón: de la tabla a lo que hay en ella, y atrás.
    h.get_by_label("Dato global: operaciones").click_accesskit();
    h.run_steps(4);
    h.get_by_label("Función: doble");
    h.key_press_modifiers(Modifiers::ALT, Key::ArrowLeft);
    h.run_steps(4);
    h.get_by_label("Dato global: operaciones");
    h.get_by_label("Distancia");
    h.get_by_label("2").click();
    h.run_steps(4);
    capturar(&mut h, "grafo_2");
    // Con la ventana ancha caben las cinco columnas; con la pequeña, los bordes dicen cuántos quedan y llevan a ellos.
    assert_eq!(h.query_all_by_label_contains("más a la").count(), 0, "todo a la vista");
    h.set_size([960.0, 600.0].into());
    h.run_steps(4);
    capturar(&mut h, "grafo_2_pequeno");
    for lado in ["a la izquierda", "a la derecha"] {
        for _ in 0..4 {
            let Some(b) = h.query_by_label_contains(lado) else { break };
            b.click();
            h.run_steps(3);
        }
        assert!(h.query_by_label_contains(lado).is_none(), "se llega al final {lado}");
    }
    capturar(&mut h, "grafo_2_derecha");
    h.set_size([1440.0, 900.0].into());
    h.run_steps(4);
    ctx.set_theme(eframe::egui::Theme::Light);
    h.run_steps(4);
    capturar(&mut h, "grafo_claro");
    ctx.set_theme(eframe::egui::Theme::Dark);
    h.set_size([960.0, 600.0].into());
    h.run_steps(4);
    capturar(&mut h, "grafo_pequeno");
    h.set_size([1440.0, 900.0].into());
    h.run_steps(2);
    h.key_press(Key::Space);
    h.run_steps(4);
    h.get_by_label("Desensamblado");
    // Una estructura nueva, y a quién apunta el parámetro.
    ir(&mut h, "sumar");
    h.key_press(Key::T);
    h.run_steps(3);
    h.key_press_modifiers(Modifiers::COMMAND, Key::A);
    h.event(Event::Text("struct factura { int64_t numero; int32_t cantidad; ".into()));
    h.run_steps(2);
    h.get_by_label("Definir estructura").click();
    h.run_steps(3);
    h.get_by_label("Cancelar");
    capturar(&mut h, "estructura_error");
    h.event(Event::Text("}".into()));
    h.run_steps(2);
    h.key_press_modifiers(Modifiers::COMMAND, Key::Enter);
    h.run_steps(2);
    esperar(&mut h);
    assert!(h.query_by_label("Cancelar").is_none(), "se ha definido");
    h.key_press(Key::Y);
    h.run_steps(3);
    h.event(Event::Text("int64_t sumar(struct factura *f)".into()));
    h.run_steps(2);
    h.key_press(Key::Enter);
    h.run_steps(2);
    esperar(&mut h);
    h.key_press(Key::X);
    h.run_steps(4);
    h.get_by_label_contains("factura.numero, lee");
    capturar(&mut h, "estructura_aplicada");
}

fn capturable(ruta: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(ruta)
}
fn escribir(h: &mut Harness<App>, t: &str) {
    h.event(eframe::egui::Event::Text(t.into()));
    h.run_steps(2);
    h.key_press(eframe::egui::Key::Enter);
    h.run_steps(2);
}

/// Nombres de una clase, una función y una variable en programas que no son nativos: se ven, se guardan y siguen al reabrir.
#[test]
fn renombrar_en_un_programa_gestionado() {
    use eframe::egui::Key;
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let (base, lua) = (d.path().join("datos"), d.path().join("tienda.luac"));
    std::fs::copy(capturable("tests/bytecode/inventario-5.4.luac"), &lua).unwrap();
    let mut h = ventana(base.clone(), [1440.0, 900.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(lua.clone(), &ctx);
    esperar(&mut h);
    let texto = |base: &Path| {
        let mut v = vec![];
        fn mira(d: &Path, v: &mut Vec<String>) {
            for e in std::fs::read_dir(d).unwrap().flatten() {
                if e.path().is_dir() { mira(&e.path(), v) } else if e.path().extension().is_some_and(|x| x == "lua") { v.push(std::fs::read_to_string(e.path()).unwrap()) }
            }
        }
        mira(&base.join("proyectos"), &mut v);
        v
    };
    capturar(&mut h, "gestionado");
    // Sin nada elegido, se dice cómo.
    h.key_press(Key::L);
    h.run_steps(3);
    h.get_by_label_contains("Elige antes el nombre");
    h.state_mut().elegir("ordenadas");
    h.run_steps(3);
    h.key_press(Key::L);
    h.run_steps(3);
    capturar(&mut h, "gestionado_renombrar");
    escribir(&mut h, "por_nombre");
    esperar(&mut h);
    capturar(&mut h, "gestionado_renombrado");
    for t in texto(&base) { assert!(t.contains("por_nombre(") && !t.contains("ordenadas"), "{t}") }
    // Un nombre que no se puede poner se dice y no queda guardado.
    h.key_press(Key::L);
    h.run_steps(3);
    escribir(&mut h, "end");
    esperar(&mut h);
    h.get_by_label_contains("no se puede llamar «end»");
    capturar(&mut h, "gestionado_rechazado");
    for t in texto(&base) { assert!(t.contains("por_nombre(") && !t.contains("ordenadas"), "{t}") }
    drop(h);
    // Al reabrir está todo, sin analizar otra vez.
    let mut h = ventana(base.clone(), [1440.0, 900.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(lua, &ctx);
    esperar(&mut h);
    h.state_mut().elegir("por_nombre");
    h.run_steps(3);
    // Vacío, vuelve el del programa.
    h.key_press(Key::L);
    h.run_steps(3);
    h.key_press(Key::Backspace);
    h.run_steps(2);
    h.key_press(Key::Enter);
    h.run_steps(2);
    esperar(&mut h);
    for t in texto(&base) { assert!(t.contains("ordenadas(") && !t.contains("por_nombre"), "{t}") }
}

/// Todo se alcanza sin ratón: la lista, el código, un nombre, lo que lo define, los paneles y el cierre.
#[test]
fn sin_raton() {
    use eframe::egui::{Key, Modifiers as M};
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let lua = d.path().join("tienda.luac");
    std::fs::copy(capturable("tests/bytecode/inventario-5.4.luac"), &lua).unwrap();
    let mut h = ventana(d.path().join("datos"), [960.0, 600.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(lua, &ctx);
    esperar(&mut h);
    let elegida = |h: &Harness<App>| h.state().elegido();
    // Abajo hasta la línea de `ordenadas(a.cosas)`, y a la derecha hasta ese nombre.
    for _ in 0..80 {
        h.key_press(Key::ArrowDown);
        h.run_steps(1);
        if elegida(&h).0.contains("in ordenadas(") { break }
    }
    for _ in 0..12 {
        h.key_press(Key::ArrowRight);
        h.run_steps(1);
        if elegida(&h).1.as_deref() == Some("ordenadas") { break }
    }
    assert_eq!(elegida(&h).1.as_deref(), Some("ordenadas"));
    capturar(&mut h, "teclado_nombre");
    h.key_press(Key::Enter);
    h.run_steps(3);
    assert!(elegida(&h).0.contains("function ordenadas("), "{:?}", elegida(&h));
    h.key_press_modifiers(M::ALT, Key::ArrowLeft);
    h.run_steps(3);
    assert!(elegida(&h).0.contains("in ordenadas("), "{:?}", elegida(&h));
    // Por su nombre, y si no existe se dice.
    for (n, dice) in [("ordenadas", None), ("no_existe", Some("No hay nada que se llame no_existe"))] {
        h.key_press(Key::G);
        h.run_steps(3);
        escribir(&mut h, n);
        h.run_steps(2);
        if let Some(t) = dice { h.get_by_label_contains(t); }
    }
    assert!(elegida(&h).0.contains("function ordenadas("));
    // Lo que se busca por su nombre queda elegido: se puede renombrar sin más.
    h.key_press(Key::G);
    h.run_steps(3);
    escribir(&mut h, "ordenadas");
    h.run_steps(2);
    h.key_press(Key::L);
    h.run_steps(3);
    h.get_by_role_and_label(eframe::egui::accesskit::Role::Button, "Renombrar");
    h.key_press(Key::Escape);
    h.run_steps(2);
    // El proyecto es otro programa: sus archivos se recorren con las flechas desde la lista.
    h.key_press_modifiers(M::COMMAND, Key::PageDown);
    h.run_steps(3);
    let antes = elegida(&h);
    h.key_press_modifiers(M::COMMAND, Key::F);
    h.run_steps(3);
    h.key_press(Key::Tab);
    h.run_steps(3);
    capturar(&mut h, "teclado_lista");
    h.key_press(Key::ArrowDown);
    h.run_steps(2);
    h.key_press(Key::Enter);
    h.run_steps(3);
    let uno = elegida(&h).2;
    assert_ne!(uno, antes.2, "la lista se recorre con el teclado");
    h.key_press(Key::Escape);
    h.key_press_modifiers(M::COMMAND, Key::Num3);
    h.run_steps(3);
    escribir(&mut h, "tornillo");
    h.run_steps(3);
    h.get_by_label_contains("resultado");
    h.key_press(Key::Escape);
    h.key_press(Key::F1);
    h.run_steps(3);
    capturar(&mut h, "atajos");
    h.key_press(Key::Escape);
    h.run_steps(3);
    // Ningún botón se anuncia con el dibujo del icono.
    let mudos = h.query_all_by_role(eframe::egui::accesskit::Role::Button).filter_map(|x| x.accesskit_node().label()).filter(|l| l.trim().is_empty() || l.chars().any(|c| ('\u{e000}'..='\u{f8ff}').contains(&c))).count();
    assert_eq!(mudos, 0);
    // Un menú, solo con el teclado: se abre, se elige y se cierra.
    for _ in 0..4 { h.key_press(Key::Tab); h.run_steps(2); }
    h.key_press(Key::Enter);
    h.run_steps(3);
    h.get_by_label("Tema claro");
    h.key_press(Key::ArrowDown);
    h.run_steps(2);
    h.key_press(Key::Enter);
    h.run_steps(4);
    assert!(h.query_by_label("Tema claro").is_none() && h.query_by_label("Tema oscuro").is_none(), "el menú sigue abierto");
    h.key_press(Key::Escape);
    h.run_steps(2);
    // El proyecto se cierra con el último programa.
    h.key_press_modifiers(M::COMMAND, Key::PageUp);
    h.run_steps(2);
    h.key_press_modifiers(M::COMMAND, Key::W);
    h.run_steps(2);
    h.get_by_label("Abrir programa");
}

/// Un archivo de cada familia: se abre, se ve su código, se busca en él, se mira el grafo, se cierra y se reabre. Y los que
/// no se pueden abrir lo dicen, sin repetir el nombre y sin dejar la ventana a medias.
#[test]
fn cada_familia() {
    use eframe::egui::{Key, Modifiers as M};
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let lee = |r: &str| std::fs::read(capturable(r)).unwrap();
    let exe = d.path().join("nativo");
    assert!(std::process::Command::new("gcc").args(["-O1", "-w", "-o"]).arg(&exe).arg(capturable("tests/programas/bits.c")).arg("-lm").status().expect("hace falta gcc").success());
    let elf = std::fs::read(&exe).unwrap();
    // Un módulo con una función exportada, `suma`.
    let wasm = b"\0asm\x01\0\0\0\x01\x07\x01\x60\x02\x7f\x7f\x01\x7f\x03\x02\x01\0\x07\x08\x01\x04suma\0\0\x0a\x09\x01\x07\0\x20\0\x20\x01\x6a\x0b".to_vec();
    let lua = lee("tests/bytecode/inventario-5.4.luac");
    let hbc = lee("crates/lev-jsbc/tests/datos/hbc/96-O/cierres.hbc");
    // Nombre, contenido y algo que tiene que verse en el código.
    let buenos: Vec<(&str, Vec<u8>, &str)> = vec![
        ("nativo.elf", elf.clone(), "return"),
        ("movil.dex", lee("tests/bytecode/saludo.dex"), "Hola"),
        ("inventario.luac", lua.clone(), "tornillo"),
        ("paquete.asar", lee("crates/lev-jsbc/tests/datos/v8/e14.6.asar"), "Cuenta"),
        ("hermes.hbc", hbc.clone(), "function"),
        ("modulo.wasm", wasm.clone(), "suma"),
        ("fuego.js", "const saludo = 'ok';\nfunction saluda(a) { return saludo + a }\nconsole.log(saluda(1));\n".into(), "saluda"),
    ];
    for tam in [[1280.0, 800.0], [960.0, 600.0]] {
        let base = d.path().join(format!("datos{}", tam[0]));
        let mut h = ventana(base, tam);
        h.run_steps(4);
        let ctx = h.ctx.clone();
        for (n, b, t) in &buenos {
            let r = d.path().join(n);
            std::fs::write(&r, b).unwrap();
            for vez in 0..2 {
                h.state_mut().analizar(r.clone(), &ctx);
                esperar(&mut h);
                assert_eq!(h.state().error(), None, "{n}, vez {vez}");
                h.key_press_modifiers(M::COMMAND, Key::Num3);
                h.run_steps(3);
                h.key_press_modifiers(M::COMMAND, Key::A);
                escribir(&mut h, t);
                h.run_steps(2);
                assert!(h.query_by_label_contains("resultado").is_some() && h.query_by_label("Sin resultados").is_none(), "{n}: no se encuentra «{t}»");
                capturar(&mut h, &format!("familia_{}_{}", tam[0], n.split('.').next().unwrap()));
                h.key_press(Key::Escape);
                h.run_steps(2);
                h.key_press(Key::Space);
                h.run_steps(3);
                h.key_press(Key::Space);
                h.run_steps(2);
                // Se cierra todo lo que abrió: se vuelve al inicio.
                for _ in 0..8 {
                    if h.query_by_label("Abrir programa").is_some() { break }
                    h.key_press_modifiers(M::COMMAND, Key::W);
                    h.run_steps(2);
                }
                h.get_by_label("Abrir programa");
            }
        }
    }
    let azar: Vec<u8> = (0..5000u32).map(|i| (i.wrapping_mul(2654435761) >> 13) as u8).collect();
    let enorme = d.path().join("enorme.bin");
    std::fs::File::create(&enorme).unwrap().set_len(5 << 30).unwrap();
    let malos: Vec<(&str, Vec<u8>, &str)> = vec![
        ("vacio", vec![], "No se pudo abrir vacio: el archivo está vacío."),
        ("desconocido.bin", azar, "No se pudo abrir desconocido.bin: el contenido no corresponde"),
        ("nota.txt", b"hola, soy texto\n".to_vec(), "No se pudo abrir nota.txt: es un archivo de texto, no un programa compilado."),
        ("cortado", elf[..9000].to_vec(), "No se pudo abrir cortado: empieza como un programa ELF, pero está cortado o dañado"),
        ("cortado.exe", [&b"MZ"[..], &[0; 58], &[0x80, 0, 0, 0], &[0; 64], b"PE\0\0\x64\x86"].concat(), "No se pudo abrir cortado.exe: empieza como un programa de Windows, pero está cortado o dañado"),
        ("cortado.zip", b"PK\x03\x04\x14\0\0\0\x08\0aaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_vec(), "No se pudo abrir cortado.zip: ZIP: archivo cortado: falta el directorio central"),
        ("enorme.bin", vec![], "No se pudo abrir enorme.bin: ocupa 5.0 GB y el máximo es de 4 GB."),
        ("no_esta", vec![], "No se pudo abrir no_esta: no existe"),
        // Estos sí se reconocen: el programa se abre y dice qué le pasa.
        ("cortado.luac", lua[..400].to_vec(), "No se pudo decompilar: tamaño imposible: archivo cortado o dañado."),
        ("cortado.hbc", hbc[..600].to_vec(), "No se pudo decompilar:"),
    ];
    let mut h = ventana(d.path().join("malos"), [960.0, 600.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    for (n, b, dice) in malos {
        let r = d.path().join(n);
        if n != "enorme.bin" && n != "no_esta" { std::fs::write(&r, b).unwrap() }
        h.state_mut().analizar(r, &ctx);
        esperar(&mut h);
        let v: Vec<String> = h.query_all_by_label_contains("No se pudo").filter_map(|x| x.accesskit_node().label().or_else(|| x.accesskit_node().value())).collect();
        assert!(v.iter().any(|x| x.starts_with(dice)), "{n}: {v:?}, y no «{dice}»");
        capturar(&mut h, &format!("malo_{}", n.replace('.', "_")));
    }
}

/// Un nombre larguísimo y una línea de un mega no rompen la ventana más pequeña, y se puede cancelar.
#[test]
fn nombres_largos_y_cancelar() {
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let largo = "a_very_long_".repeat(16);
    let r = d.path().join(format!("{largo}.js"));
    let n = "nombre_que_no_se_acaba_nunca_".repeat(12);
    std::fs::write(&r, format!("function {n}({n}a) {{ return {n}a }}\nvar datos = \"{}\";\n{}", "x".repeat(1 << 20), format!("{n}(1);\n").repeat(3))).unwrap();
    let mut h = ventana(d.path().join("datos"), [960.0, 600.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(r.clone(), &ctx);
    h.run_steps(2);
    // «Cancelar» no se sale por la derecha.
    if let Some(b) = h.query_by_label("Cancelar") {
        assert!(b.rect().right() <= 960.0, "{:?}", b.rect());
        capturar(&mut h, "largo_analizando");
        h.get_by_label("Cancelar").click();
    }
    esperar(&mut h);
    h.state_mut().analizar(r, &ctx);
    esperar(&mut h);
    let t = std::time::Instant::now();
    h.run_steps(20);
    assert!(t.elapsed().as_secs() < 10, "la línea larga frena la ventana: {:?}", t.elapsed());
    capturar(&mut h, "largo");
    h.state_mut().elegir(&n);
    h.run_steps(3);
    h.key_press(eframe::egui::Key::L);
    h.run_steps(3);
    let b = h.get_by_role_and_label(eframe::egui::accesskit::Role::Button, "Renombrar").rect();
    assert!(b.right() <= 960.0 && b.bottom() <= 600.0, "{b:?}");
    capturar(&mut h, "largo_renombrar");
    h.key_press(eframe::egui::Key::Escape);
    h.run_steps(2);
    h.key_press(eframe::egui::Key::X);
    h.run_steps(3);
    capturar(&mut h, "largo_referencias");
    h.key_press(eframe::egui::Key::Space);
    h.run_steps(4);
    capturar(&mut h, "largo_grafo");
}

/// Con muchos archivos y el elegido fuera de la vista, del filtro se pasa a la lista con el tabulador.
#[test]
fn lista_larga_con_teclado() {
    use eframe::egui::{Key, Modifiers as M};
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let r = d.path().join("muchos.asar");
    // Un asar: cabecera con longitudes, JSON y los archivos detrás.
    let archivos: Vec<(String, String)> = (0..120).map(|i| (format!("m{i:03}.js"), format!("exports.f{i} = function (a) {{ return a + {i} }};\n"))).collect();
    let (mut pos, mut cuerpo, mut json) = (0, String::new(), vec![]);
    for (n, t) in &archivos {
        json.push(format!("\"{n}\":{{\"size\":{},\"offset\":\"{pos}\"}}", t.len()));
        pos += t.len();
        cuerpo += t;
    }
    let mut j = format!("{{\"files\":{{{}}}}}", json.join(",")).into_bytes();
    let n = j.len() as u32;
    while j.len() % 4 != 0 { j.push(0) }
    let k = j.len() as u32;
    let mut b: Vec<u8> = [4, k + 8, k + 4, n].iter().flat_map(|x| x.to_le_bytes()).collect();
    b.extend(j);
    b.extend(cuerpo.bytes());
    std::fs::write(&r, b).unwrap();
    let mut h = ventana(d.path().join("datos"), [960.0, 600.0]);
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(r, &ctx);
    esperar(&mut h);
    // El proyecto reúne los archivos.
    for _ in 0..200 {
        if h.state().archivos() > 50 { break }
        h.key_press_modifiers(M::COMMAND, Key::PageDown);
        h.run_steps(1);
    }
    assert!(h.state().archivos() > 50, "{}", h.state().archivos());
    // Lejos del principio, y la lista otra vez arriba.
    for _ in 0..60 { h.key_press_modifiers(M::COMMAND, Key::ArrowDown); h.run_steps(1); }
    let antes = h.state().elegido().2;
    h.hover_at(eframe::egui::pos2(100.0, 500.0));
    h.event(eframe::egui::Event::MouseWheel { unit: eframe::egui::MouseWheelUnit::Point, delta: eframe::egui::vec2(0.0, 20000.0), phase: eframe::egui::TouchPhase::Move, modifiers: M::NONE, source: eframe::egui::MouseWheelSource::Wheel });
    h.run_steps(30);
    h.key_press_modifiers(M::COMMAND, Key::F);
    h.run_steps(3);
    h.key_press(Key::Tab);
    h.run_steps(3);
    capturar(&mut h, "lista_larga");
    h.key_press(Key::ArrowDown);
    h.run_steps(2);
    h.key_press(Key::Enter);
    h.run_steps(3);
    let uno = h.state().elegido().2;
    assert!(uno.is_some() && uno != antes, "{uno:?}");
    h.key_press(Key::End);
    h.run_steps(3);
    h.key_press(Key::Enter);
    h.run_steps(3);
    assert_ne!(h.state().elegido().2, uno, "Fin lleva a la última");
}

#[derive(Debug)]
struct Soltado(PathBuf);
impl eframe::egui::DroppedFile for Soltado {
    fn path(&self) -> &std::path::Path { &self.0 }
    fn bytes(&self) -> Result<Vec<u8>, String> { std::fs::read(&self.0).map_err(|e| e.to_string()) }
}

/// Soltar un archivo lo abre, y exportar lleva a la carpeta elegida lo que se ve, con sus nombres: solo falta el diálogo del
/// sistema, que lo sustituye la prueba.
#[test]
fn soltar_y_exportar() {
    use eframe::egui::{Key, Modifiers as M};
    use leviathan::gui::Pedido;
    use std::sync::{Arc, Mutex};
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let exe = d.path().join("cuentas");
    assert!(std::process::Command::new("gcc").args(["-O1", "-w", "-o"]).arg(&exe).arg(capturable("tests/persistencia/cuentas.c")).arg("-lm").status().expect("hace falta gcc").success());
    let lua = d.path().join("tienda.luac");
    std::fs::copy(capturable("tests/bytecode/inventario-5.4.luac"), &lua).unwrap();
    // Lo que contestará el diálogo, y lo que se le ha preguntado.
    let (respuesta, pedidos) = (Arc::new(Mutex::new(None::<PathBuf>)), Arc::new(Mutex::new(vec![])));
    let mut h = ventana(d.path().join("datos"), [960.0, 600.0]);
    let (r, p) = (respuesta.clone(), pedidos.clone());
    let app = std::mem::replace(h.state_mut(), App::nueva(d.path().join("nada")));
    *h.state_mut() = app.con_rutas(move |x| { p.lock().unwrap().push(x); r.lock().unwrap().clone() });
    h.run_steps(4);
    // Mientras se arrastra se dice que se puede soltar.
    h.input_mut().hovered_files = vec![Default::default(); 2];
    h.run_steps(1);
    capturar(&mut h, "arrastrando");
    h.input_mut().hovered_files.clear();
    h.input_mut().dropped_files = vec![Arc::new(Soltado(lua)), Arc::new(Soltado(exe))];
    h.run_steps(1);
    h.input_mut().dropped_files.clear();
    esperar(&mut h);
    assert_eq!(h.state().error(), None);
    let nombre = |h: &Harness<App>| h.state().documento().unwrap_or_default();
    let exporta = |h: &mut Harness<App>, a: Option<PathBuf>| {
        let n = pedidos.lock().unwrap().len();
        *respuesta.lock().unwrap() = a;
        h.key_press_modifiers(M::COMMAND, Key::E);
        h.run_steps(2);
        for _ in 0..200 {
            if pedidos.lock().unwrap().len() > n { break }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
        h.run_steps(3);
        pedidos.lock().unwrap().last().cloned().unwrap()
    };
    let ir_a = |h: &mut Harness<App>, n: &str| for t in [Key::PageUp, Key::PageDown] {
        for _ in 0..6 {
            if nombre(h) == n { return }
            h.key_press_modifiers(M::COMMAND, t);
            h.run_steps(2);
        }
    };
    let destino = d.path().join("destino");
    std::fs::create_dir(&destino).unwrap();
    // El nativo, a un archivo.
    ir_a(&mut h, "cuentas");
    assert_eq!(nombre(&h), "cuentas");
    let c = destino.join("salida.c");
    assert_eq!(exporta(&mut h, Some(c.clone())), Pedido::Programa("cuentas.c".into()));
    assert!(std::fs::read_to_string(&c).unwrap().contains("ingresar("));
    h.get_by_label_contains("Se ha exportado a");
    // El de Lua, a una carpeta; y otra vez, sin pisar la primera.
    ir_a(&mut h, "tienda.luac");
    for n in ["tienda.luac-fuentes", "tienda.luac-fuentes_2"] {
        assert_eq!(exporta(&mut h, Some(destino.clone())), Pedido::CarpetaDestino);
        assert!(std::fs::read_to_string(destino.join(n).join("principal.lua")).unwrap().contains("ordenadas"), "{n}");
    }
    // El proyecto.
    h.key_press_modifiers(M::COMMAND, Key::PageDown);
    h.run_steps(2);
    let que = nombre(&h);
    exporta(&mut h, Some(destino.clone()));
    assert!(destino.join("proyecto/INFORME.md").is_file(), "{que}");
    // Si se cancela no pasa nada, y si no se puede escribir se dice.
    let antes = std::fs::read_dir(&destino).unwrap().count();
    exporta(&mut h, None);
    assert_eq!((h.state().error(), std::fs::read_dir(&destino).unwrap().count()), (None, antes));
    exporta(&mut h, Some(c.join("dentro_de_un_archivo")));
    assert!(h.state().error().is_some_and(|e| e.starts_with("No se pudo exportar a")), "{:?}", h.state().error());
}

/// Pedir propuestas, verlas, aceptar unas y rechazar otras, cancelar y que el proceso falle: nada cambia sin aceptarlo.
#[test]
fn propuestas_de_la_ia() {
    use eframe::egui::{Key, Modifiers as M, Theme};
    use leviathan::gui::Pedido;
    use std::sync::{Arc, Mutex};
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let exe = d.path().join("cuentas");
    assert!(std::process::Command::new("gcc").args(["-O1", "-w", "-s", "-o"]).arg(&exe).arg(capturable("tests/persistencia/cuentas.c")).arg("-lm").status().expect("hace falta gcc").success());
    let motor = fingida::motor(d.path());
    let respuesta = Arc::new(Mutex::new(fingida::modelo(d.path(), "buena")));
    let mut h = ventana(d.path().join("datos"), [1440.0, 900.0]);
    let (r, programa) = (respuesta.clone(), motor.clone());
    let app = std::mem::replace(h.state_mut(), App::nueva(d.path().join("nada")));
    *h.state_mut() = app.con_motor(motor).con_rutas(move |x| Some(match x { Pedido::Modelo => r.lock().unwrap().clone(), _ => programa.clone() }));
    h.run_steps(4);
    let ctx = h.ctx.clone();
    h.state_mut().analizar(exe, &ctx);
    esperar(&mut h);
    let texto = |h: &Harness<App>| h.state().codigo_visto();
    let hasta = |h: &mut Harness<App>, que: &str, f: &dyn Fn(&Harness<App>) -> bool| {
        for _ in 0..600 {
            h.step();
            if f(h) { h.run_steps(3); return }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        panic!("no llega: {que}; error: {:?}", h.state().error());
    };
    let original = texto(&h);
    // Sin modelo no se pide nada: se explica y se puede elegir o descargar.
    h.key_press(Key::P);
    h.run_steps(3);
    assert!(!h.state().ia_trabajando());
    h.get_by_label_contains("nada del programa sale de él");
    capturar(&mut h, "ia_sin_modelo");
    // Se elige ahí mismo, y lo que ya no está se dice.
    let pulsa = |h: &mut Harness<App>, q: &str| {
        h.get_by_label(q).click();
        h.run_steps(2);
        std::thread::sleep(std::time::Duration::from_millis(200));
        h.run_steps(3);
    };
    pulsa(&mut h, "Elegir programa");
    assert!(h.query_by_label("Pedir para esta función").is_none());
    *respuesta.lock().unwrap() = d.path().join("borrado.gguf");
    pulsa(&mut h, "Elegir modelo");
    h.get_by_label_contains("No está ");
    capturar(&mut h, "ia_falta_modelo");
    h.set_size([960.0, 600.0].into());
    h.run_steps(4);
    capturar(&mut h, "ia_falta_modelo_pequena");
    h.set_size([1440.0, 900.0].into());
    h.run_steps(4);
    *respuesta.lock().unwrap() = fingida::modelo(d.path(), "buena");
    pulsa(&mut h, "Elegir modelo");
    assert!(h.query_by_label("Pedir para esta función").is_some());
    // Y se recuerda.
    assert!(std::fs::read_dir(d.path().join("datos")).unwrap().flatten().any(|f| std::fs::read_to_string(f.path()).is_ok_and(|t| t.contains("buena.gguf"))));
    h.get_by_label("Opciones de la IA").click();
    h.run_steps(3);
    h.get_by_label("Configurar la IA…").click();
    h.run_steps(3);
    let elegir = |h: &mut Harness<App>| for q in ["Elegir programa", "Elegir modelo"] {
        h.get_by_label(q).click();
        h.run_steps(2);
        std::thread::sleep(std::time::Duration::from_millis(200));
        h.run_steps(3);
    };
    // Fuera de este equipo no se manda nada.
    h.get_by_label("Usar uno que ya está abierto").click();
    h.run_steps(2);
    h.get_by_label("Dirección del que está abierto").focus();
    h.run_steps(2);
    h.get_by_label("Dirección del que está abierto").type_text("http://ejemplo.invalid:80");
    h.run_steps(3);
    h.get_by_label("Guardar").click();
    h.run_steps(2);
    h.get_by_label_contains("sin nombres de equipo");
    capturar(&mut h, "ia_configurar_abierto");
    elegir(&mut h);
    capturar(&mut h, "ia_configurar");
    h.get_by_label("Guardar").click();
    h.run_steps(3);
    assert!(h.query_by_label("Pedir para esta función").is_some());
    // Una función: se propone, y el código sigue como estaba.
    h.get_by_label("Pedir para esta función").click();
    h.run_steps(1);
    hasta(&mut h, "la primera función", &|h| !h.state().ia_trabajando());
    assert_eq!(h.state().error(), None);
    let n = h.state().propuestas();
    assert!(n > 1, "{n}");
    assert_eq!(texto(&h), original);
    capturar(&mut h, "ia_propuestas");
    // Aceptar una con el ratón; rechazar otra con el teclado.
    let botones = |h: &Harness<App>, que: &str| h.query_all_by_label_contains(que).filter_map(|b| b.accesskit_node().label()).filter(|t| t.starts_with(&format!("{que} nombre_"))).collect::<Vec<_>>();
    let primero = botones(&h, "Aceptar")[0].clone();
    h.get_by_label(&primero).click();
    h.run_steps(2);
    esperar(&mut h);
    assert!(texto(&h).contains(primero.trim_start_matches("Aceptar ")), "{primero}\n{}", texto(&h));
    assert_eq!(h.state().propuestas(), n - 1);
    let codigo = texto(&h);
    h.query_all_by_label_contains("Propuesta de la IA. ").next().unwrap().focus();
    h.run_steps(2);
    h.key_press(Key::ArrowDown);
    h.run_steps(2);
    capturar(&mut h, "ia_teclado");
    h.key_press(Key::Delete);
    h.run_steps(3);
    assert_eq!((h.state().propuestas(), texto(&h)), (n - 2, codigo));
    // Todas, en grupo.
    h.get_by_label("Pedir para todas").click();
    h.run_steps(1);
    hasta(&mut h, "todas", &|h| !h.state().ia_trabajando());
    assert_eq!(h.state().error(), None);
    capturar(&mut h, "ia_todas");
    ctx.set_theme(Theme::Light);
    h.run_steps(3);
    capturar(&mut h, "ia_claro");
    ctx.set_theme(Theme::Dark);
    h.set_size([960.0, 600.0].into());
    h.run_steps(4);
    capturar(&mut h, "ia_pequena");
    let m = h.state().propuestas();
    assert!(m > 10);
    // En grupo entran resúmenes y variables; lo demás, solo si se marca, y para esa vez.
    let boton = |h: &Harness<App>, que: &str| { let t = h.query_all_by_label_contains(que).find_map(|b| b.accesskit_node().label()).unwrap_or_else(|| panic!("falta {que}")); let n: usize = t.rsplit_once('(').unwrap().1.trim_end_matches(')').parse().unwrap(); (t, n) };
    let (t, k) = boton(&h, "Aceptar resúmenes y variables (");
    assert!(k > 0 && k < m, "{k} de {m}");
    h.get_by_label(&t).click();
    h.run_steps(2);
    esperar(&mut h);
    assert_eq!((h.state().propuestas(), h.state().error()), (m - k, None));
    h.get_by_label("Qué se acepta en grupo").click();
    h.run_steps(3);
    for q in ["funciones", "parámetros", "campos"] { h.get_by_label(&format!("Nombres de {q}")).click(); h.run_steps(2); }
    capturar(&mut h, "ia_grupo");
    h.key_press(Key::Escape);
    h.run_steps(3);
    let (t, k) = boton(&h, "Aceptar marcadas (");
    assert_eq!(k, h.state().propuestas());
    h.get_by_label(&t).click();
    h.run_steps(2);
    esperar(&mut h);
    assert_eq!((h.state().propuestas(), h.state().error()), (0, None));
    capturar(&mut h, "ia_aceptadas");
    // Con un modelo lento se cancela, y lo que hay se conserva.
    let cambia = |h: &mut Harness<App>, modo: &str| {
        *respuesta.lock().unwrap() = fingida::modelo(d.path(), modo);
        h.get_by_label("Opciones de la IA").click();
        h.run_steps(3);
        h.get_by_label("Configurar la IA…").click();
        h.run_steps(3);
        elegir(h);
        h.get_by_label("Guardar").click();
        h.run_steps(3);
    };
    let antes = texto(&h);
    cambia(&mut h, "lenta");
    h.key_press(Key::P);
    h.run_steps(2);
    assert!(h.state().ia_trabajando(), "{:?}", h.state().error());
    // Avisa, y no empieza hasta que se le diga.
    hasta(&mut h, "el aviso", &|h| h.query_by_label("Empezar").is_some());
    h.get_by_label_contains("quedan libres 12,2 GB");
    capturar(&mut h, "ia_aviso_lento");
    h.get_by_label("Cancelar").click();
    h.run_steps(1);
    hasta(&mut h, "que no empiece", &|h| !h.state().ia_trabajando());
    h.key_press(Key::P);
    h.run_steps(2);
    hasta(&mut h, "el aviso otra vez", &|h| h.query_by_label("Empezar").is_some());
    h.get_by_label("Empezar").click();
    h.run_steps(1);
    hasta(&mut h, "lo que lleva leído", &|h| h.query_by_label_contains(": leído el ").is_some());
    hasta(&mut h, "que piensa", &|h| h.query_by_label_contains("pensando la respuesta").is_some());
    capturar(&mut h, "ia_trabajando");
    h.get_by_label("Cancelar").click();
    h.run_steps(1);
    hasta(&mut h, "la cancelación", &|h| !h.state().ia_trabajando());
    assert_eq!((h.state().error(), texto(&h)), (None, antes.clone()));
    // Si el proceso falla se dice, y todo sigue.
    for modo in ["muere", "no_arranca", "basura"] {
        cambia(&mut h, modo);
        h.key_press(Key::P);
        h.run_steps(1);
        hasta(&mut h, modo, &|h| !h.state().ia_trabajando());
        assert!(h.state().error().is_some_and(|e| e.contains("La IA no ha podido")), "{modo}: {:?}", h.state().error());
        assert_eq!(texto(&h), antes);
    }
    capturar(&mut h, "ia_error");
    h.key_press_modifiers(M::COMMAND, Key::Num4);
    h.run_steps(3);
}
