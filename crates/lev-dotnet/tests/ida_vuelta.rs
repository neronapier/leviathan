//! Ida y vuelta: fuente → compilar → decompilar → recompilar → misma salida. Solo se ejecutan los programas de `tests/programas`.
mod comun;
use std::path::Path;

fn probar(n: &str) {
    probar_ext(n, "cs");
}

/// `ext`: lenguaje del original. La vuelta es siempre C#.
fn probar_ext(n: &str, ext: &str) {
    let Some(sdk) = comun::sdk() else { return };
    std::thread::scope(|h| {
        for conf in ["Release", "Debug"] {
            let sdk = &sdk;
            h.spawn(move || {
                let w = comun::carpeta(&format!("ida-{n}-{conf}"));
                let (a, b) = (w.join("a"), w.join("b"));
                std::fs::create_dir_all(&a).unwrap();
                comun::proyecto(n, ext, &a);
                comun::compilar(sdk, &a, conf, &w.join("oa"));
                let dll = format!("{n}.dll");
                let original = std::fs::read(w.join("oa").join(&dll)).unwrap();
                let (s, c) = lev_dotnet::decompilar_con_cifras(&original).unwrap();
                assert_eq!(c.fallidos, 0, "{n} {conf}: métodos sin traducir\n{}", s.notas.join("\n"));
                comun::escribir(&s, &b);
                comun::con_fsharp(&w.join("oa"), &b);
                if ext != "cs" {
                    assert!(s.notas.iter().any(|n| n.starts_with("sin equivalente en C#")), "{n}: falta la nota de lo que no tiene equivalente");
                }
                comun::compilar(sdk, &b, conf, &w.join("ob"));
                let (x, y) = (comun::ejecutar(sdk, &w.join("oa").join(&dll)), comun::ejecutar(sdk, &w.join("ob").join(&dll)));
                assert!(x.1.lines().count() > 5, "{n}: el programa original no dice nada");
                assert_eq!(x, y, "{n} {conf}: la salida cambia tras la ida y vuelta");
                println!("{n} {conf}: {} métodos, {} goto, {} líneas de salida iguales", c.metodos, c.gotos, x.1.lines().count());
            });
        }
    });
}

macro_rules! programas {
    ($($n:ident),*) => { $(#[test] fn $n() { probar(stringify!($n)); })* };
}
programas!(basico, clausuras, iteradores, asincronos, moderno, flujo, rincones, rincones2, rincones3, cadenas);

#[test]
fn visual() {
    probar_ext("visual", "vb");
}
#[test]
fn visual_tardio() {
    probar_ext("visual_tardio", "vb");
}
#[test]
fn funcional() {
    probar_ext("funcional", "fs");
}

