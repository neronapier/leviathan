//! Lua y JavaScript compilados, con la aplicación entera: identificar, ficha y decompilar. Los programas son propios.
use leviathan::analisis::{analizar, Contenido, Control, Documento};
use leviathan::identificar::{identificar_bytes, Clase};
use leviathan::{ficha, verificar::Opciones};
use std::path::{Path, PathBuf};
use std::process::Command;

fn raiz(r: &str) -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join(r) }
fn lee(r: &str) -> Vec<u8> { std::fs::read(raiz(r)).unwrap_or_else(|e| panic!("{r}: {e}")) }
fn hbc(r: &str) -> Vec<u8> { lee(&format!("crates/lev-jsbc/tests/datos/hbc/{r}.hbc")) }

fn abrir(d: &Path, nombre: &str, b: &[u8]) -> Vec<Documento> {
    std::fs::write(d.join(nombre), b).unwrap();
    analizar(&d.join(nombre), &d.join(format!("{nombre}.sal")), &Opciones { entradas: 5, demostrar: false, ..Default::default() }, &Control::default()).unwrap()
}
fn doc<'a>(v: &'a [Documento], n: &str) -> &'a Documento {
    v.iter().find(|d| d.nombre == n).unwrap_or_else(|| panic!("falta {n} en {:?}", v.iter().map(|d| &d.nombre).collect::<Vec<_>>()))
}
fn fuente(d: &Documento, r: &str) -> PathBuf {
    if let Contenido::Fallo(e) = &d.contenido { panic!("{}: {e}", d.nombre) }
    let p = d.dir.join("fuentes").join(r);
    assert!(p.is_file(), "falta {}", p.display());
    p
}
fn salida(orden: &mut Command) -> String {
    let o = orden.output().unwrap();
    assert!(o.status.success(), "{orden:?}: {}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}
/// Ejecuta en Node, con diez segundos como mucho.
fn node(js: &Path) -> String { salida(Command::new("timeout").args(["10", "node"]).arg(raiz("crates/lev-jsbc/tests/datos/correr.js")).arg(js)) }

/// ZIP sin comprimir.
fn zip(v: &[(&str, &[u8])]) -> Vec<u8> {
    let crc = |b: &[u8]| !b.iter().fold(!0u32, |c, x| (0..8).fold(c ^ *x as u32, |c, _| if c & 1 != 0 { c >> 1 ^ 0xedb8_8320 } else { c >> 1 }));
    let (mut o, mut dir) = (vec![], vec![]);
    for (n, d) in v {
        let mut c = [20u16, 0, 0, 0, 0].map(u16::to_le_bytes).concat();
        c.extend([crc(d), d.len() as u32, d.len() as u32].map(u32::to_le_bytes).concat());
        c.extend([n.len() as u16, 0].map(u16::to_le_bytes).concat());
        dir.extend([&b"PK\x01\x02\x14\0"[..], &c, &[0; 10], &(o.len() as u32).to_le_bytes(), n.as_bytes()].concat());
        o.extend([&b"PK\x03\x04"[..], &c, n.as_bytes(), d].concat());
    }
    let (i, n) = (o.len() as u32, (v.len() as u16).to_le_bytes());
    o.extend(&dir);
    o.extend([&b"PK\x05\x06\0\0\0\0"[..], &n, &n, &(dir.len() as u32).to_le_bytes(), &i.to_le_bytes(), &[0, 0]].concat());
    o
}
/// Paquete de Electron con archivos en su raíz.
fn asar(v: &[(&str, &[u8])]) -> Vec<u8> {
    let (mut json, mut datos) = (vec![], vec![]);
    for (n, d) in v {
        json.push(format!("\"{n}\":{{\"offset\":\"{}\",\"size\":{}}}", datos.len(), d.len()));
        datos.extend(*d);
    }
    let mut j = format!("{{\"files\":{{{}}}}}", json.join(",")).into_bytes();
    let n = j.len() as u32;
    j.resize(j.len().next_multiple_of(4), 0);
    let r = j.len() as u32;
    [[4, r + 8, r + 4, n].map(u32::to_le_bytes).concat(), j, datos].concat()
}

#[test]
fn lua() {
    let d = tempfile::tempdir().unwrap();
    let bien = String::from_utf8(lee("tests/bytecode/inventario.txt")).unwrap();
    // El programa da lo mismo en todas las versiones: las que no están instaladas se comprueban con la 5.5.
    for (v, con) in [("5.1", "lua5.1"), ("5.2", "lua5.5"), ("5.3", "lua5.5"), ("5.4", "lua5.5"), ("5.5", "lua5.5"), ("jit", "luajit")] {
        let b = lee(&format!("tests/bytecode/inventario-{v}.luac"));
        let t = identificar_bytes(&b);
        assert_eq!((t.clase, t.motor.unwrap().nombre), (Clase::Bytecode, "lev-lua"), "{v}");
        let f = ficha::analizar(&b);
        assert_eq!((&f.formato[..], &f.lenguaje[..], &f.decompilable[..]), (&if v == "jit" { "LuaJIT compilado".into() } else { format!("Lua {v} compilado") }[..], "Lua", "Sí, a Lua"));
        let docs = abrir(d.path(), &format!("inventario-{v}.luac"), &b);
        let p = fuente(&docs[0], "principal.lua");
        let t = std::fs::read_to_string(&p).unwrap();
        for x in ["Inventario", "guardar", "cantidad no válida", "for ", "while "] { assert!(t.contains(x), "{v}: falta {x}\n{t}") }
        assert_eq!(salida(Command::new("timeout").args(["10", con]).arg(&p)), bien, "{v}\n{t}");
    }
    // Una versión que no se admite se reconoce y se explica.
    let mut b = lee("tests/bytecode/inventario-5.1.luac");
    b[4] = 0x50;
    let docs = abrir(d.path(), "antiguo.luac", &b);
    let Contenido::Fallo(e) = &docs[0].contenido else { panic!("5.0 no se admite") };
    assert!(e.contains("Lua 5.0 no admitido"), "{e}");
}

#[test]
fn hermes() {
    let d = tempfile::tempdir().unwrap();
    let original = node(&raiz("crates/lev-jsbc/tests/datos/js/programa_lexico.js"));
    for v in [74, 76, 83, 84, 85, 89, 90, 94, 96, 98, 99] {
        let b = hbc(&format!("{v}-O/programa_lexico"));
        let t = identificar_bytes(&b);
        assert_eq!((t.clase, t.motor.unwrap().nombre), (Clase::Bytecode, "lev-jsbc"));
        let f = ficha::analizar(&b);
        assert_eq!((f.compilador, &f.decompilable[..]), (format!("Hermes (bytecode versión {v})"), "Sí, a JavaScript"));
        let docs = abrir(d.path(), &format!("lexico{v}.hbc"), &b);
        assert_eq!(node(&fuente(&docs[0], "programa.js")), original, "{v}");
    }
    let mut b = hbc("96-O/programa_lexico");
    b[8] = 97;
    assert!(ficha::analizar(&b).decompilable.starts_with("No: bytecode de Hermes versión 97"));
    let docs = abrir(d.path(), "otra.hbc", &b);
    let Contenido::Fallo(e) = &docs[0].contenido else { panic!("la 97 no se admite") };
    assert!(e.contains("versión 97") && e.contains("no se ha contrastado"), "{e}");
}

/// React Native: el bytecode va en `assets` y el resto es Java. Suelto y dentro de otro paquete.
#[test]
fn dentro_de_un_apk() {
    let d = tempfile::tempdir().unwrap();
    let (h, l) = (hbc("96-O/cierres"), lee("tests/bytecode/inventario-5.3.luac"));
    let apk = zip(&[("AndroidManifest.xml", b"<manifest/>"), ("classes.dex", &lee("tests/bytecode/saludo.dex")), ("assets/index.android.bundle", &h), ("assets/guiones/inventario.lua", &l), ("assets/web/suelto.js", b"function f() { return 1 === 2; }")]);
    let original = node(&raiz("crates/lev-jsbc/tests/datos/js/cierres.js"));
    for (n, b) in [("app.apk", apk.clone()), ("app.xapk", zip(&[("base.apk", &apk)]))] {
        let docs = abrir(d.path(), n, &b);
        let java = doc(&docs, if n == "app.apk" { "app.apk" } else { "base.apk" });
        assert!(std::fs::read_to_string(fuente(java, "Saludo.java")).unwrap().contains("Hola, "));
        let js = doc(&docs, "index.android.bundle");
        assert_eq!(js.ficha.formato, "JavaScript (Hermes)");
        assert_eq!(node(&fuente(js, "programa.js")), original);
        fuente(doc(&docs, "inventario.lua"), "principal.lua");
        assert!(!docs.iter().any(|d| d.nombre == "suelto.js"));
    }
    // Sin Hermes, el mismo archivo es texto.
    let apk = zip(&[("AndroidManifest.xml", b"<manifest/>"), ("classes.dex", &lee("tests/bytecode/saludo.dex")), ("assets/index.android.bundle", b"var a = function () { return 1 === 2 }; console.log(a());")]);
    let docs = abrir(d.path(), "texto.apk", &apk);
    assert_eq!(doc(&docs, "index.android.bundle").ficha.formato, "JavaScript");
}

/// Electron con bytenode: el arranque es texto y el resto, caché de V8.
#[test]
fn dentro_de_electron() {
    let d = tempfile::tempdir().unwrap();
    let v8 = lee("crates/lev-jsbc/tests/datos/v8/suma.jsc");
    assert_eq!(ficha::analizar(&v8).compilador, "V8 14.6.202.34");
    let mut otra = v8.clone();
    otra[4..8].copy_from_slice(&[1, 2, 3, 4]);
    let clases = ["10.2", "11.3", "12.4", "13.6", "14.6"].map(|v| (format!("clases{v}.jsc"), lee(&format!("crates/lev-jsbc/tests/datos/v8/{v}/clases.jsc"))));
    let movil = hbc("99-O/clases");
    let mut dentro: Vec<(&str, &[u8])> = vec![("main.js", b"const b = require(\"bytenode\");\nmodule.exports = require(\"./suma.jsc\");\n"), ("suma.jsc", &v8), ("otra.jsc", &otra), ("movil.hbc", &movil)];
    dentro.extend(clases.iter().map(|(n, b)| (n.as_str(), &b[..])));
    let paquete = asar(&dentro);
    let docs = abrir(d.path(), "app.asar", &paquete);
    fuente(doc(&docs, "main.js"), "programa.js");
    assert_eq!(node(&fuente(doc(&docs, "movil.hbc"), "programa.js")), node(&raiz("crates/lev-jsbc/tests/datos/js/clases.js")));
    let suma = doc(&docs, "suma.jsc");
    assert_eq!((suma.ficha.compilador.as_str(), suma.ficha.lenguaje.as_str()), ("V8 14.6.202.34", "JavaScript o TypeScript"));
    // Compilado sin `--no-lazy`: el cuerpo de `suma` no está en el archivo y se dice.
    let t = std::fs::read_to_string(fuente(suma, "programa.js")).unwrap();
    assert!(t.contains("console.log(suma(2, 3), \"hola\")") && t.contains("V8 aún no la había compilado"), "{t}");
    for v in ["10.2", "11.3", "12.4", "13.6", "14.6"] {
        let js = fuente(doc(&docs, &format!("clases{v}.jsc")), "programa.js");
        assert_eq!(node(&js), node(&raiz("crates/lev-jsbc/tests/datos/js/clases.js")), "{v}");
    }
    let Contenido::Fallo(e) = &doc(&docs, "otra.jsc").contenido else { panic!("versión no admitida") };
    assert!(e.contains("04030201") && e.contains("no se decompila"), "{e}");
}

/// Paquetes hechos y probados con el propio Electron, que comprime los punteros; y sus `.jsc` sueltos.
#[test]
fn hechos_con_electron() {
    let d = tempfile::tempdir().unwrap();
    let datos = |n: &str| format!("crates/lev-jsbc/tests/datos/v8/{n}");
    let usa = |js: &Path| salida(Command::new("timeout").args(["10", "node"]).arg(raiz(&datos("usa.js"))).arg(js));
    let bien = usa(&raiz(&datos("modulo.js")));
    for (v, completa) in [("e12.4", "V8 12.4.254.20"), ("e13.6", "V8 13.6.233.17"), ("e14.6", "V8 14.6.202.34"), ("e15.6", "V8 15.6.75.113")] {
        let docs = abrir(d.path(), &format!("{v}.asar"), &lee(&datos(&format!("{v}.asar"))));
        fuente(doc(&docs, "main.js"), "programa.js");
        let c = doc(&docs, "cuentas.jsc");
        assert_eq!(c.ficha.compilador, completa);
        assert_eq!(usa(&fuente(c, "programa.js")), bien, "{v}");
        let b = lee(&datos(&format!("{v}/clases.jsc")));
        assert!(ficha::analizar(&b).decompilable.starts_with("Sí"), "{v}");
        let docs = abrir(d.path(), &format!("{v}.jsc"), &b);
        assert_eq!(node(&fuente(&docs[0], "programa.js")), node(&raiz("crates/lev-jsbc/tests/datos/js/clases.js")), "{v}");
    }
}

/// Un `.jsc` suelto: identificar, ficha y decompilar.
#[test]
fn v8_suelto() {
    let d = tempfile::tempdir().unwrap();
    let b = lee("crates/lev-jsbc/tests/datos/v8/13.6/sintaxis.jsc");
    let f = ficha::analizar(&b);
    assert!(f.compilador.starts_with("V8 13.6.") && f.decompilable.starts_with("Sí"), "{} {}", f.compilador, f.decompilable);
    let docs = abrir(d.path(), "sintaxis.jsc", &b);
    assert_eq!(node(&fuente(&docs[0], "programa.js")), node(&raiz("crates/lev-jsbc/tests/datos/v8/js/sintaxis.js")));
}
