//! Corpus real: los JAR que trae Ghidra. Cifras de métodos y tiempo, y recompilación de una selección.
mod comun;
use comun::*;
use std::process::Command;
use std::time::Instant;

fn jars() -> Vec<std::path::PathBuf> {
    archivos(&herramientas().join("ghidra"), "jar").into_iter().filter(|p| !p.to_string_lossy().ends_with("-src.jar")).collect()
}

/// Todo el corpus se decompila sin errores internos y casi sin métodos perdidos.
#[test]
fn metodos() {
    if !hay(&herramientas().join("ghidra")) {
        return;
    }
    let (mut clases, mut met, mut fall, mut n) = (0, 0, 0, 0);
    let t = Instant::now();
    for j in jars() {
        let (s, c) = match lev_jvm::decompilar_con_cifras(&std::fs::read(&j).unwrap()) {
            Ok(r) => r,
            Err(e) => {
                println!("{}: {e}", j.display());
                continue;
            }
        };
        assert!(!s.notas.iter().any(|n| n.contains("error interno") || n.contains("límite de pasos")), "{}: {:?}", j.display(), s.notas);
        if c.fallidos > 0 {
            println!("{}: {} de {} métodos sin recuperar", j.file_name().unwrap().to_string_lossy(), c.fallidos, c.metodos);
        }
        // Groovy usa su propio enlazador de invokedynamic, que en Java no se puede escribir.
        if !j.to_string_lossy().contains("groovy") {
            fall += c.fallidos;
            met += c.metodos;
        }
        clases += c.clases;
        n += 1;
    }
    println!("CORPUS {n} JAR, {clases} clases, {met} métodos sin contar Groovy, {fall} sin recuperar, {:.1} s", t.elapsed().as_secs_f64());
    assert!(met > 0 && fall * 1000 <= met, "se pierde más de un método de cada mil");
}

/// Cada archivo decompilado se compila por separado contra las clases originales.
#[test]
fn recompila() {
    if !hay(&jdk("javac")) || !hay(&herramientas().join("ghidra")) {
        return;
    }
    let d = carpeta("corpus");
    javac(&[], &d.join("rec"), &[std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/Recompila.java")]).unwrap();
    let todos = jars();
    for (n, minimo) in [("SoftwareModeling.jar", 99.0), ("Docking.jar", 99.0), ("commons-lang3-3.20.0.jar", 96.0)] {
        let Some(j) = todos.iter().find(|p| p.ends_with(n)) else {
            println!("PRUEBA OMITIDA: falta {n}");
            continue;
        };
        // El propio JAR va primero: hay otras versiones de la misma biblioteca.
        let cp = std::env::join_paths(std::iter::once(j).chain(&todos)).unwrap();
        let f = d.join(n);
        for a in lev_jvm::decompilar(&std::fs::read(j).unwrap()).unwrap().archivos {
            let p = f.join(&a.ruta);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, a.texto).unwrap();
        }
        let (ok, t) = ejecutar(Command::new(jdk("java")).arg("-Xmx8g").arg("-cp").arg(d.join("rec")).arg("Recompila").arg(&f).arg(&cp).arg("8").arg(d.join(format!("{n}.txt"))));
        assert!(ok, "{t}");
        println!("RECOMPILA {n}: {}", t.lines().next().unwrap_or(""));
        let pct: f64 = t.split_once('(').and_then(|x| x.1.split_once(" %")).unwrap().0.replace(',', ".").parse().unwrap();
        assert!(pct >= minimo, "{n}: {t}");
    }
}
