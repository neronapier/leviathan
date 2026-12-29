//! Ofuscadores: un programa propio pasa por `tests/ofuscador` (nombres ilegales o repetidos, flujo con basura y en
//! desorden), que no cambia lo que hace; lo decompilado tiene que compilar y dar la misma salida.
mod comun;
use std::path::Path;
use std::sync::OnceLock;

/// El ofuscador, compilado una vez por ejecución.
fn ofuscador(sdk: &Path) -> &'static Path {
    static O: OnceLock<std::path::PathBuf> = OnceLock::new();
    O.get_or_init(|| {
        let w = comun::carpeta("ofuscador");
        std::fs::create_dir_all(w.join("src")).unwrap();
        std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ofuscador/ofuscador.cs"), w.join("src/ofuscador.cs")).unwrap();
        std::fs::write(w.join("src/ofuscador.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net10.0</TargetFramework><LangVersion>latest</LangVersion><Nullable>enable</Nullable></PropertyGroup></Project>").unwrap();
        comun::compilar(sdk, &w.join("src"), "Release", &w.join("bin"));
        w.join("bin/ofuscador.dll")
    })
}

fn probar(n: &str, ext: &str, conf: &str, modos: &[&str]) {
    let Some(sdk) = comun::sdk() else { return };
    let o = ofuscador(&sdk);
    let w = comun::carpeta(&format!("ofus-{n}"));
    let a = w.join("a");
    std::fs::create_dir_all(&a).unwrap();
    comun::proyecto(n, ext, &a);
    comun::compilar(&sdk, &a, conf, &w.join("oa"));
    let dll = format!("{n}.dll");
    let limpia = comun::ejecutar(&sdk, &w.join("oa").join(&dll));
    std::thread::scope(|h| {
        for modo in modos {
            let (sdk, w, dll, limpia) = (&sdk, &w, &dll, &limpia);
            h.spawn(move || {
                let v = w.join(modo);
                std::fs::create_dir_all(v.join("oa")).unwrap();
                let rc = format!("{n}.runtimeconfig.json");
                std::fs::copy(w.join("oa").join(&rc), v.join("oa").join(&rc)).unwrap();
                let r = comun::dotnet(sdk).arg(o).arg(w.join("oa").join(dll)).arg(v.join("oa").join(dll)).arg(modo).output().unwrap();
                assert!(r.status.success(), "el ofuscador falla: {}", String::from_utf8_lossy(&r.stderr));
                let x = comun::ejecutar(sdk, &v.join("oa").join(dll));
                assert_eq!(&x, limpia, "{n} {modo}: el ofuscador ha cambiado el programa");
                let d = std::fs::read(v.join("oa").join(dll)).unwrap();
                let (s, c) = lev_dotnet::decompilar_con_cifras(&d).unwrap();
                assert_eq!(c.fallidos, 0, "{n} {modo}: métodos sin traducir\n{}", s.notas.join("\n"));
                assert_eq!(s.notas.iter().any(|x| x.starts_with("nombres ofuscados")), *modo != "flujo", "{n} {modo}: nota de nombres");
                assert_eq!(s.notas.iter().any(|x| x.starts_with("condiciones que siempre valen lo mismo")), modo.contains("flujo"), "{n} {modo}: nota de flujo");
                // Los nombres nuevos no dependen de la ejecución.
                let otra = lev_dotnet::decompilar(&d).unwrap();
                assert!(s.archivos.iter().zip(&otra.archivos).all(|(a, b)| a.ruta == b.ruta && a.texto == b.texto), "{n} {modo}: salida no determinista");
                comun::escribir(&s, &v.join("b"));
                comun::compilar(sdk, &v.join("b"), conf, &v.join("ob"));
                let hecha = std::fs::read_dir(v.join("ob")).unwrap().flatten().map(|e| e.path()).find(|p| p.to_string_lossy().ends_with(".runtimeconfig.json")).unwrap();
                let y = comun::ejecutar(sdk, Path::new(&hecha.to_string_lossy().replace(".runtimeconfig.json", ".dll")));
                assert_eq!(x, y, "{n} {modo}: la salida cambia tras la ida y vuelta");
                println!("{n} {conf} {modo}: {} métodos, {} goto, {} líneas de salida iguales", c.metodos, c.gotos, x.1.lines().count());
            });
        }
    });
}

#[test]
fn nombres_y_flujo() {
    probar("rincones2", "cs", "Release", &["ilegales", "repetidos+flujo"]);
}
#[test]
fn maquinas_de_estados() {
    probar("asincronos", "cs", "Debug", &["flujo", "ilegales+flujo", "repetidos"]);
}
#[test]
fn constructores() {
    probar("cadenas", "cs", "Debug", &["ilegales+flujo", "repetidos"]);
}
#[test]
fn bucles_y_filtros() {
    probar("flujo", "cs", "Release", &["flujo", "repetidos+flujo"]);
}
#[test]
fn de_vb() {
    probar("visual", "vb", "Release", &["ilegales+flujo"]);
}
