//! Recorre la ventana sin pantalla. Con LEVIATHAN_CAPTURAS=carpeta guarda imágenes para revisarla.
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
