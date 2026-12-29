//! Fuente → javac (→ D8) → decompilar → javac → misma salida.
mod comun;
use comun::*;

#[test]
fn jvm() {
    if !hay(&jdk("javac")) {
        return;
    }
    // Versión mínima de Java en la que compila cada programa.
    let minima = |p: &str| match p {
        "Numeros" | "Antiguo" => 8,
        "Modernas" => 21,
        _ => 17,
    };
    let mut casos = vec![];
    for p in PROGRAMAS {
        for v in [8, 11, 17, 21, 25].into_iter().filter(|v| *v >= minima(p)) {
            for g in ["", "-g", "-g:none"] {
                casos.push((p, v, g));
            }
        }
    }
    let raiz = carpeta("jvm");
    todos(&casos, |(p, v, g)| {
        let caso = format!("{p}-{v}{}", g.replace(':', "_"));
        let d = raiz.join(&caso);
        let v = v.to_string();
        let mut ops = vec!["--release", v.as_str()];
        ops.extend((!g.is_empty()).then_some(*g));
        javac(&ops, &d.join("clases"), &[programa(p)])?;
        vuelta(p, &caso, &d, &d.join("clases"), &jar_de(&d.join("clases")))
    });
}

#[test]
fn dex() {
    if !hay(&jdk("javac")) || !hay(&d8()) {
        return;
    }
    let mut casos = vec![];
    for p in PROGRAMAS {
        for (api, modo) in [("21", "--debug"), ("26", "--release"), ("34", "--debug"), ("35", "--release")] {
            for g in ["-g", "-g:none"] {
                casos.push((p, api, modo, g));
            }
        }
    }
    let raiz = carpeta("dex");
    todos(&casos, |(p, api, modo, g)| {
        let caso = format!("{p}-{api}{modo}{}", g.replace(':', "_"));
        let d = raiz.join(&caso);
        javac(&[g], &d.join("clases"), &[programa(p)])?;
        let b = dex_de(&d.join("clases"), &d.join("dex"), api, modo)?;
        vuelta(p, &caso, &d, &d.join("clases"), &b)
    });
}

/// Una clase suelta, sin sus internas a la vista.
#[test]
fn clase_suelta() {
    if !hay(&jdk("javac")) {
        return;
    }
    let d = carpeta("suelta");
    for p in PROGRAMAS {
        javac(&[], &d, &[programa(p)]).unwrap();
        let s = lev_jvm::decompilar(&std::fs::read(d.join(format!("{p}.class"))).unwrap()).unwrap();
        assert_eq!(s.lenguaje, "Java");
        assert_eq!(s.archivos[0].ruta, format!("{p}.java"));
        assert!(!s.notas.iter().any(|n| n.contains("no recuperado") || n.contains("error interno")), "{:?}", s.notas);
    }
}
