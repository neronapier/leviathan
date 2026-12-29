//! Fuente Kotlin → kotlinc (→ D8) → decompilar → javac → misma salida.
//! kotlinc no viene con las herramientas: su carpeta se da en `LEV_KOTLINC`; sin ella la prueba se omite y lo dice.
mod comun;
use comun::*;
use std::path::{Path, PathBuf};
use std::process::Command;

const KOTLIN: [&str; 6] = ["Datos", "Funciones", "Propiedades", "Control", "Corrutinas", "Bloqueos"];

fn cp(v: &[&Path]) -> std::ffi::OsString {
    std::env::join_paths(v).unwrap()
}

fn java_con(cp: &std::ffi::OsStr, n: &str) -> (bool, String) {
    ejecutar(Command::new(jdk("java")).args(["-ea", "-Dstdout.encoding=UTF-8", "-cp"]).arg(cp).arg(format!("{n}Kt")))
}

/// Decompila, recompila contra la biblioteca adaptada, ejecuta y compara.
fn vuelta_kotlin(caso: &str, n: &str, d: &Path, bytes: &[u8], bib: &[&Path], bueno: &str) -> Result<usize, String> {
    let (s, c) = lev_jvm::decompilar_con_cifras(bytes).map_err(|e| format!("{caso}: {e}"))?;
    if c.fallidos > 0 || s.notas.iter().any(|n| n.contains("no recuperado") || n.contains("error interno")) {
        return Err(format!("{caso}: {} métodos sin recuperar\n{}", c.fallidos, s.notas.join("\n")));
    }
    let f = d.join("fuentes");
    for a in &s.archivos {
        let p = f.join(&a.ruta);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, &a.texto).unwrap();
    }
    let nuevas = d.join("nuevas");
    let con = cp(bib);
    javac(&["-proc:none", "-cp", con.to_str().unwrap()], &nuevas, &archivos(&f, "java")).map_err(|e| format!("{caso}: no recompila\n{e}"))?;
    let mut v = vec![nuevas.as_path()];
    v.extend(bib);
    let (_, b) = java_con(&cp(&v), n);
    if bueno != b {
        return Err(format!("{caso}: salida distinta\n--- original\n{bueno}\n--- decompilado\n{b}"));
    }
    Ok(c.metodos)
}

#[test]
fn jvm_y_dex() {
    let lib = std::env::var_os("LEV_KOTLINC").map(PathBuf::from).unwrap_or_else(|| herramientas().join("kotlinc")).join("lib");
    if !hay(&lib.join("kotlin-compiler.jar")) || !hay(&jdk("javac")) || !hay(&d8()) {
        return;
    }
    let raiz = carpeta("kotlin");
    let (std_, anot, adaptada) = (lib.join("kotlin-stdlib.jar"), lib.join("annotations-13.0.jar"), raiz.join("stdlib-java.jar"));
    // `cargo test` compila los ejemplos en la carpeta de su perfil, por encima de la de las pruebas.
    let yo = std::env::current_exe().unwrap();
    let adapta = yo.ancestors().map(|d| d.join("examples/adapta_kotlin")).find(|p| p.exists()).expect("falta el ejemplo adapta_kotlin");
    let (ok, t) = ejecutar(Command::new(&adapta).arg(&std_).arg(&adaptada));
    assert!(ok, "{t}");
    todos(&KOTLIN, |n| {
        let d = raiz.join(n);
        let clases = d.join("clases");
        let fuente = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programas/kotlin").join(format!("{n}.kt"));
        let (ok, t) = ejecutar(Command::new(jdk("java")).arg("-cp").arg(lib.join("kotlin-compiler.jar")).args(["org.jetbrains.kotlin.cli.jvm.K2JVMCompiler", "-no-stdlib", "-no-reflect", "-cp"]).arg(cp(&[&std_, &anot])).arg("-d").arg(&clases).arg(&fuente));
        if !ok {
            return Err(format!("{n}: kotlinc\n{t}"));
        }
        let (ok, bueno) = java_con(&cp(&[&clases, &std_, &anot]), n);
        if !ok || bueno.lines().count() < 8 {
            return Err(format!("{n}: el original no se ejecuta bien\n{bueno}"));
        }
        let bib = [adaptada.as_path(), anot.as_path()];
        let mut total = vuelta_kotlin(n, n, &d.join("jvm"), &jar_de(&clases), &bib, &bueno)?;
        for (api, modo) in [("21", "--debug"), ("26", "--release"), ("35", "--release")] {
            let x = d.join(format!("dex{api}"));
            total += vuelta_kotlin(&format!("{n} DEX {api} {modo}"), n, &x, &dex_de(&clases, &x.join("dex"), api, modo)?, &bib, &bueno)?;
        }
        Ok(total)
    });
}
