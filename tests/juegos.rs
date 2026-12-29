//! Juegos abiertos con la aplicación entera: carpeta, ZIP y archivo suelto. Los archivos son propios, no de un juego.
use leviathan::analisis::{analizar, Contenido, Control, Documento};
use leviathan::verificar::Opciones;
use std::path::Path;
#[path = "../crates/lev-juegos/tests/comun/gm.rs"]
mod gm;
#[path = "../crates/lev-juegos/tests/comun/ue.rs"]
mod ue;
#[path = "../crates/lev-juegos/tests/comun/cc.rs"]
mod cc;
#[path = "../crates/lev-juegos/tests/comun/so.rs"]
mod so;
#[path = "../crates/lev-juegos/tests/comun/cry.rs"]
mod cry;

fn crc(b: &[u8]) -> u32 {
    !b.iter().fold(!0u32, |c, x| (0..8).fold(c ^ *x as u32, |c, _| if c & 1 != 0 { c >> 1 ^ 0xedb8_8320 } else { c >> 1 }))
}
/// ZIP sin comprimir.
fn zip(v: &[(&str, Vec<u8>)]) -> Vec<u8> {
    let (mut o, mut dir) = (vec![], vec![]);
    for (n, d) in v {
        let mut c = vec![];
        for x in [20u16, 0, 0, 0, 0] { c.extend(x.to_le_bytes()) }
        for x in [crc(d), d.len() as u32, d.len() as u32] { c.extend(x.to_le_bytes()) }
        c.extend((n.len() as u16).to_le_bytes());
        c.extend([0, 0]);
        dir.extend([&b"PK\x01\x02\x14\0"[..], &c, &[0; 10], &(o.len() as u32).to_le_bytes(), n.as_bytes()].concat());
        o.extend([&b"PK\x03\x04"[..], &c, n.as_bytes(), d].concat());
    }
    let i = o.len() as u32;
    let n = (v.len() as u16).to_le_bytes();
    o.extend(&dir);
    o.extend([&b"PK\x05\x06\0\0\0\0"[..], &n, &n, &(dir.len() as u32).to_le_bytes(), &i.to_le_bytes(), &[0, 0]].concat());
    o
}
fn abrir(ruta: &Path, salida: &Path) -> Vec<Documento> {
    analizar(ruta, salida, &Opciones { entradas: 20, demostrar: false, ..Default::default() }, &Control::default()).unwrap()
}
/// Abre los mismos archivos como carpeta y como ZIP, y exige lo mismo de los dos.
fn carpeta_y_zip(v: &[(&str, Vec<u8>)], comprueba: &dyn Fn(&[Documento], &Path)) {
    let d = tempfile::tempdir().unwrap();
    let c = d.path().join("juego");
    for (n, b) in v {
        std::fs::create_dir_all(c.join(n).parent().unwrap()).unwrap();
        std::fs::write(c.join(n), b).unwrap();
    }
    std::fs::write(d.path().join("juego.zip"), zip(v)).unwrap();
    for (ruta, sal) in [("juego", "s1"), ("juego.zip", "s2")] {
        let s = d.path().join(sal);
        let docs = abrir(&d.path().join(ruta), &s);
        assert!(docs.iter().all(|d| !matches!(d.contenido, Contenido::Fallo(_))), "{ruta}");
        comprueba(&docs, &s.join("juego/fuentes"));
    }
}
fn notas(d: &Documento) -> &[String] {
    match &d.contenido { Contenido::Fuentes(s) => &s.notas, _ => panic!("sin fuentes") }
}
fn lee(d: &Path, r: &str) -> String {
    std::fs::read_to_string(d.join(r)).unwrap_or_else(|e| panic!("{r}: {e}"))
}

#[test]
fn rpg_maker() {
    let guion = b"(() => {\n    const nombre = \"Saludo\";\n    console.log(nombre);\n})();\n".to_vec();
    let v = [
        ("js/rmmz_core.js", b"Utils.RPGMAKER_VERSION = \"1.8.0\";\nfunction Utils() {}\n".to_vec()),
        ("js/libs/otra.js", b"function otra() { return 1 === 2; }".to_vec()),
        ("js/plugins/Saludo.js", guion.clone()),
        ("data/CommonEvents.json", br#"[null,{"id":1,"name":"Inicio","switchId":1,"trigger":0,"list":[{"code":355,"indent":0,"parameters":["Saludo.di()"]},{"code":0,"indent":0,"parameters":[]}]}]"#.to_vec()),
    ];
    carpeta_y_zip(&v, &|docs, f| {
        assert_eq!(docs[0].nombre, "Juego de RPG Maker");
        assert!(docs[0].ficha.to_string().contains("MZ 1.8.0"), "{}", docs[0].ficha);
        assert_eq!(lee(f, "js/plugins/Saludo.js").as_bytes(), guion);
        assert!(lee(f, "data/CommonEvents.json.eventos.txt").contains("| Saludo.di()"));
        // El JavaScript no se decompila además como programa aparte.
        assert_eq!(docs.iter().filter(|d| matches!(d.contenido, Contenido::Fuentes(_))).count(), 1);
        assert!(notas(&docs[0]).iter().any(|n| n.contains("bibliotecas públicas")));
    });
    // Un archivo de datos suelto.
    let d = tempfile::tempdir().unwrap();
    std::fs::write(d.path().join("Weapons.rxdata"), b"\x04\x08[\x07i\x06T").unwrap();
    abrir(&d.path().join("Weapons.rxdata"), &d.path().join("s"));
    assert_eq!(lee(&d.path().join("s/juego/fuentes"), "Weapons.rxdata.json"), "[1,true]\n");
}

#[test]
fn gamemaker() {
    let c = gm::Codigo { nombre: "gml_Object_oPuerta_Create_0", texto: "
        push.e 3
        pop.v.e -1 llaves
    " };
    let b = gm::juego(17, &[c], &[]);
    let comprueba = |docs: &[Documento], f: &Path, r: &str| {
        assert_eq!(docs[0].nombre, "Juego de GameMaker");
        assert_eq!(notas(&docs[0]), Vec::<String>::new());
        assert_eq!(lee(f, &format!("{r}/codigo/objetos/oPuerta/Create_0.gml")), "llaves = 3;\n");
    };
    carpeta_y_zip(&[("assets/game.droid", b.clone())], &|docs, f| comprueba(docs, f, "assets/game.droid"));
    let d = tempfile::tempdir().unwrap();
    std::fs::write(d.path().join("data.win"), b).unwrap();
    comprueba(&abrir(&d.path().join("data.win"), &d.path().join("s")), &d.path().join("s/juego/fuentes"), "data.win");
}

#[test]
fn unreal() {
    let comprueba = |docs: &[Documento], f: &Path, r: &str| {
        assert_eq!(docs[0].nombre, "Juego de Unreal Engine");
        assert_eq!(notas(&docs[0]), Vec::<String>::new());
        assert!(lee(f, &format!("{r}.blueprint.txt")).contains("while (veces < 10) {\n            veces = veces + 1;"));
    };
    carpeta_y_zip(&[("assets/Puerta.uasset", ue::blueprint())], &|docs, f| comprueba(docs, f, "assets/Puerta.uasset"));
    let d = tempfile::tempdir().unwrap();
    std::fs::write(d.path().join("Puerta.uasset"), ue::blueprint()).unwrap();
    comprueba(&abrir(&d.path().join("Puerta.uasset"), &d.path().join("s")), &d.path().join("s/juego/fuentes"), "Puerta.uasset");
}

/// Un `.ucas` no dice qué es: se identifica y se abre por el índice que tiene al lado. Sin él, se dice qué falta.
#[test]
fn unreal_suelto() {
    let d = tempfile::tempdir().unwrap();
    let r = |n: &str| d.path().join(n);
    let (t, c) = ue::iostore(&[(2, "Mapas/nota.txt", b"hola", None)], 0);
    std::fs::write(r("faro.ucas"), &c).unwrap();
    let falta = analizar(&r("faro.ucas"), &r("s0"), &Opciones::default(), &Control::default());
    assert!(falta.err().unwrap().to_string().contains("falta a su lado faro.utoc"));
    std::fs::write(r("faro.utoc"), &t).unwrap();
    for n in ["faro.ucas", "faro.utoc"] {
        let docs = abrir(&r(n), &r(&format!("s-{n}")));
        assert_eq!(docs[0].nombre, "Juego de Unreal Engine");
        assert_eq!(lee(&r(&format!("s-{n}/juego/fuentes")), "faro.utoc/Mapas/nota.txt"), "hola");
    }
    assert!(leviathan::ficha::analizar(&t).formato.contains("(.utoc)"));
}

#[test]
fn cocos() {
    let v = [
        ("src/settings.js", cc::AJUSTES.to_vec()),
        ("src/main.luac", cc::lua()),
        ("assets/main/index.js", b"var a = require(\"b\");\nconsole.log(a === 1);\n".to_vec()),
    ];
    carpeta_y_zip(&v, &|docs, f| {
        assert_eq!(docs[0].nombre, "Juego de Cocos2d-x");
        assert_eq!(lee(f, "src/main.lua"), "-- Lua 5.1\nprint(\"hola\")\n");
        assert!(lee(f, "assets/main/index.js").contains("console.log"));
        // Los guiones no se decompilan además como programas aparte.
        assert_eq!(docs.iter().filter(|d| matches!(d.contenido, Contenido::Fuentes(_))).count(), 1);
    });
}

#[test]
fn source() {
    let nut = b"function Abre() {\n    printl(1);\n}\n";
    let b = so::vpk(2, &[("nut", "scripts", "puerta", nut), ("lua", "lua", "menu", &cc::lua())], 0);
    let v = [("faro/gameinfo.txt", so::FICHA.to_vec()), ("faro/pak01_dir.vpk", b.clone()), ("faro/suelto.luac", cc::lua())];
    let comprueba = |docs: &[Documento], f: &Path, r: &str| {
        assert_eq!(docs[0].nombre, "Juego de Source");
        assert_eq!(notas(&docs[0]), Vec::<String>::new());
        assert_eq!(lee(f, &format!("{r}/scripts/puerta.nut")).as_bytes(), nut);
        assert_eq!(lee(f, &format!("{r}/lua/menu.lua")), "-- Lua 5.1\nprint(\"hola\")\n");
        assert_eq!(docs.iter().filter(|d| matches!(d.contenido, Contenido::Fuentes(_))).count(), 1);
    };
    carpeta_y_zip(&v, &|docs, f| {
        comprueba(docs, f, "faro/pak01_dir.vpk");
        assert_eq!(lee(f, "faro/suelto.lua"), "-- Lua 5.1\nprint(\"hola\")\n");
    });
    let d = tempfile::tempdir().unwrap();
    std::fs::write(d.path().join("x.vpk"), b).unwrap();
    comprueba(&abrir(&d.path().join("x.vpk"), &d.path().join("s")), &d.path().join("s/juego/fuentes"), "x.vpk");
}

#[test]
fn cryengine() {
    let p = cry::pak(&[("Scripts/Puerta.lua", b"Puerta = {}\n", 0), ("Scripts/menu.lua", &cc::lua(), 0), ("Libs/luz.xml", &cry::xml(), 0)]);
    carpeta_y_zip(&[("Faro.cryproject", cry::PROYECTO.to_vec()), ("Assets/datos.pak", p)], &|docs, f| {
        assert_eq!(docs[0].nombre, "Juego de CryEngine");
        assert_eq!(notas(&docs[0]), Vec::<String>::new());
        assert_eq!(lee(f, "Assets/datos.pak/Scripts/Puerta.lua"), "Puerta = {}\n");
        assert_eq!(lee(f, "Assets/datos.pak/Scripts/menu.lua"), "-- Lua 5.1\nprint(\"hola\")\n");
        assert!(lee(f, "Assets/datos.pak/Libs/luz.xml.texto.xml").contains("<Nota>hola</Nota>"));
    });
}

/// El código nativo del propio juego va al núcleo; el del motor solo se señala.
#[test]
fn nativo_del_juego() {
    if std::process::Command::new("gcc").arg("--version").output().is_err() {
        eprintln!("sin gcc: se omite");
        return;
    }
    let d = tempfile::tempdir().unwrap();
    let c = d.path().join("faro.c");
    std::fs::write(&c, "int puntos(int a, int b) { return a * 3 + b; }\n").unwrap();
    let so = d.path().join("faro.so");
    assert!(std::process::Command::new("gcc").args(["-shared", "-fPIC", "-O1", "-o"]).arg(&so).arg(&c).status().unwrap().success());
    let b = std::fs::read(so).unwrap();
    let nativos = |docs: &[Documento]| docs.iter().filter(|d| matches!(d.contenido, Contenido::Nativo { .. })).map(|d| d.nombre.clone()).collect::<Vec<_>>();
    carpeta_y_zip(&[("Faro.cryproject", cry::PROYECTO.to_vec()), ("bin/linux_x64/libGame.so", b.clone()), ("bin/linux_x64/libCryAction.so", b.clone())], &|docs, _| {
        assert_eq!(nativos(docs), ["libGame.so"]);
        assert!(notas(&docs[0]).iter().any(|n| n.starts_with("1 programas nativos")), "{:?}", notas(&docs[0]));
    });
    // Uno enorme no se decompila con el resto, pero se dice.
    std::fs::write(&c, "char relleno[9 << 20] = {1};\nint puntos(int a) { return a * 3 + relleno[a]; }\n").unwrap();
    let so = d.path().join("grande.so");
    assert!(std::process::Command::new("gcc").args(["-shared", "-fPIC", "-O1", "-o"]).arg(&so).arg(&c).status().unwrap().success());
    carpeta_y_zip(&[("Faro.cryproject", cry::PROYECTO.to_vec()), ("bin/linux_x64/libGame.so", std::fs::read(so).unwrap())], &|docs, _| {
        assert!(nativos(docs).is_empty());
        assert!(notas(&docs[0]).iter().any(|n| n.contains("libGame.so: contiene código propio del juego, pero ocupa 9 MB")), "{:?}", notas(&docs[0]));
    });
    carpeta_y_zip(&[("faro/gameinfo.txt", so::FICHA.to_vec()), ("faro/bin/linux64/server.so", b.clone()), ("bin/linux64/engine.so", b)], &|docs, _| assert_eq!(nativos(docs), ["server.so"]));
}
/// Quien abre solo el ejecutable de un juego se entera de dónde están sus recursos, y un archivo de recursos se abre solo.
#[test]
fn ejecutable_y_recursos_sueltos() {
    // Archivo de objetos de Unity, formato 22, sin ningún objeto.
    let m = [&b"2021.3.30f1\0"[..], &19u32.to_le_bytes(), &[0; 17]].concat();
    let fin = (48 + m.len()) as u64;
    let serie = [&[0; 8][..], &22u32.to_be_bytes(), &[0; 8], &(m.len() as u32).to_be_bytes(), &fin.to_be_bytes(), &fin.to_be_bytes(), &[0; 8], &m].concat();
    let d = tempfile::tempdir().unwrap();
    std::fs::create_dir(d.path().join("Faro_Data")).unwrap();
    let suelto = d.path().join("Faro_Data/globalgamemanagers");
    std::fs::write(&suelto, &serie).unwrap();
    let docs = abrir(&suelto, &d.path().join("s1"));
    assert_eq!((docs[0].ficha.formato.as_str(), docs[0].ficha.compilador.as_str()), ("Juego de Unity", "Unity 2021.3.30f1"));
    assert_eq!(leviathan::ficha::analizar(&serie).formato, "Archivo de objetos de Unity");
    if std::process::Command::new("gcc").arg("--version").output().is_err() {
        eprintln!("sin gcc: se omite");
        return;
    }
    let c = d.path().join("faro.c");
    std::fs::write(&c, "int main(int n, char **a) { return n * 3; }\n").unwrap();
    for (n, avisa) in [("Faro.x86_64", true), ("otro", false)] {
        let e = d.path().join(n);
        assert!(std::process::Command::new("gcc").args(["-O1", "-o"]).arg(&e).arg(&c).status().unwrap().success());
        let docs = abrir(&e, &d.path().join(format!("s-{n}")));
        let Contenido::Nativo { aviso, .. } = &docs[0].contenido else { panic!("no es nativo") };
        assert_eq!(aviso.as_deref().is_some_and(|a| a.contains("un juego de Unity") && a.contains("abre la carpeta")), avisa, "{aviso:?}");
    }
}
#[test]
fn quien_es_del_juego() {
    use leviathan::juegos::nativo_propio;
    use lev_juegos::{Deteccion, Motor};
    let d = |motor, variante| [Deteccion { motor, version: String::new(), variante, evidencias: vec![], cifrado: vec![] }];
    for (m, v, r, es) in [
        (Motor::Unreal, None, "Faro/Binaries/Win64/Faro-Win64-Shipping.exe", true),
        (Motor::Unreal, None, "Faro/Binaries/Win64/tbb12.dll", false),
        (Motor::Unreal, None, "Engine/Binaries/Win64/Engine.dll", false),
        (Motor::GameMaker, Some("YYC (código nativo)"), "lib/arm64-v8a/libyoyo.so", true),
        (Motor::GameMaker, Some("código intermedio"), "lib/arm64-v8a/libyoyo.so", false),
        (Motor::Cocos, None, "lib/armeabi/libcocos2dcpp.so", true),
        (Motor::Cocos, None, "lib/armeabi/libcocos2dlua.so", false),
        (Motor::Source, None, "faro/bin/client.dll", true),
        (Motor::Source, None, "bin/engine.dll", false),
        (Motor::CryEngine, None, "Bin64/CrySystem.dll", false),
        (Motor::Unity, Some("IL2CPP"), "GameAssembly.dll", false),
        (Motor::Godot, None, "bin/game.dll", false),
    ] {
        assert_eq!(nativo_propio(&d(m, v), r), es, "{r}");
    }
}
