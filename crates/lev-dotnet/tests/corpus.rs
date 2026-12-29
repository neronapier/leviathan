//! Corpus real: los ensamblados del SDK. Se decompilan todos y una parte se recompila; nunca se ejecutan.
mod comun;
use std::time::Instant;

#[test]
fn corpus_compartido() {
    let Some(sdk) = comun::sdk() else { return };
    for marco in ["Microsoft.NETCore.App", "Microsoft.AspNetCore.App"] {
        let t = Instant::now();
        let (mut n, mut m, mut mal, mut gotos) = (0, 0, 0, 0);
        for p in comun::ensamblados(&sdk.join("shared").join(marco)) {
            let d = std::fs::read(&p).unwrap();
            let (s, c) = lev_dotnet::decompilar_con_cifras(&d).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
            // Cada método perdido tiene que constar en las notas.
            assert!(s.notas.iter().filter(|x| x.contains("sin traducir")).count() >= c.fallidos, "{}: fallos sin anotar", p.display());
            assert!(!s.notas.iter().any(|x| x.contains("error interno")), "{}: fallo interno", p.display());
            n += 1;
            m += c.metodos;
            mal += c.fallidos;
            gotos += c.gotos;
        }
        println!("{marco}: {n} ensamblados, {m} métodos, {mal} sin traducir ({:.3} %), {gotos} goto, {:.2?}", 100.0 * mal as f64 / m as f64, t.elapsed());
        assert!(n > 100 && mal * 2000 < m, "{marco}: demasiados métodos sin traducir");
    }
}

/// Bibliotecas ajenas cuyo código decompilado vuelve a compilar sin un solo error.
#[test]
fn recompilar_bibliotecas() {
    let Some(sdk) = comun::sdk() else { return };
    let todas = [
        "Newtonsoft.Json", "NuGet.Versioning", "NuGet.Frameworks", "NuGet.Common", "System.CommandLine", "Microsoft.Extensions.DependencyInjection", "System.IO.Hashing", "System.CodeDom", "NuGet.Packaging",
        "Microsoft.Extensions.FileSystemGlobbing", "Microsoft.Extensions.Options", "System.Security.Cryptography.Pkcs", "System.Reflection.MetadataLoadContext", "Microsoft.ApplicationInsights", "System.Configuration.ConfigurationManager",
    ];
    let csc = std::fs::read_dir(sdk.join("sdk")).unwrap().flatten().map(|e| e.path().join("Roslyn/bincore/csc.dll")).find(|p| p.is_file()).expect("csc");
    let fallos = std::sync::Mutex::new(Vec::new());
    let (sdk, csc) = (&sdk, &csc);
    for tanda in todas.chunks(5) {
        std::thread::scope(|h| {
            for n in tanda {
                let fallos = &fallos;
                h.spawn(move || {
                    let Some(dll) = comun::del_sdk(sdk, n) else { return println!("{n}: no está en este SDK") };
                    let w = comun::carpeta(&format!("rec-{n}"));
                    let (s, c) = lev_dotnet::decompilar_con_cifras(&std::fs::read(&dll).unwrap()).unwrap();
                    comun::escribir(&s, &w.join("s"));
                    let mut r = format!("-nologo\n-nostdlib\n-unsafe\n-langversion:latest\n-warn:0\n-target:library\n-out:\"{}\"\n", w.join(format!("{n}.dll")).display());
                    if s.archivos.iter().any(|a| a.ruta.ends_with(".csproj") && a.texto.contains("<Nullable>annotations")) {
                        r.push_str("-nullable:annotations\n");
                    }
                    let mut vistos = std::collections::HashSet::from([n.to_string()]);
                    let mut refs = comun::ensamblados(&sdk.join("shared"));
                    refs.extend(std::fs::read_dir(dll.parent().unwrap()).unwrap().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "dll")));
                    for p in refs {
                        if vistos.insert(p.file_stem().unwrap().to_string_lossy().into_owned()) {
                            r.push_str(&format!("-r:\"{}\"\n", p.display()));
                        }
                    }
                    for a in s.archivos.iter().filter(|a| a.ruta.ends_with(".cs")) {
                        r.push_str(&format!("\"{}\"\n", w.join("s").join(&a.ruta).display()));
                    }
                    std::fs::write(w.join("c.rsp"), r).unwrap();
                    let o = comun::dotnet(sdk).arg(csc).arg("-noconfig").arg(format!("@{}", w.join("c.rsp").display())).output().unwrap();
                    let t = String::from_utf8_lossy(&o.stdout);
                    let e: Vec<&str> = t.lines().filter(|l| l.contains("error")).collect();
                    println!("{n}: {} métodos, {} errores al recompilar", c.metodos, e.len());
                    if !o.status.success() {
                        fallos.lock().unwrap().push(format!("{n}: {}", e.iter().take(3).copied().collect::<Vec<_>>().join("\n   ")));
                    }
                });
            }
        });
    }
    let f = fallos.into_inner().unwrap();
    assert!(f.is_empty(), "no recompilan:\n{}", f.join("\n"));
}

/// Muchas llamadas a la vez desde un grupo de rayon ajeno: ni se anidan en la pila del que espera ni cambian el resultado.
#[test]
fn desde_otro_grupo() {
    use rayon::prelude::*;
    let Some(sdk) = comun::sdk() else { return };
    let v = comun::ensamblados(&sdk.join("shared"));
    let huella = |s: &lev_comun::Salida| s.archivos.iter().map(|a| (a.ruta.clone(), a.texto.len())).collect::<Vec<_>>();
    // Pilas corrientes de 2 MB, como las de cualquier programa que use la biblioteca.
    let g = rayon::ThreadPoolBuilder::new().num_threads(16).stack_size(2 << 20).build().unwrap();
    let r: Vec<_> = g.install(|| v.par_iter().map(|p| lev_dotnet::decompilar(&std::fs::read(p).unwrap()).map(|s| huella(&s))).collect());
    assert!(r.len() > 250 && r.iter().all(|x| x.is_ok()));
    for (p, x) in v.iter().zip(&r).step_by(20) {
        assert!(huella(&lev_dotnet::decompilar(&std::fs::read(p).unwrap()).unwrap()) == *x.as_ref().unwrap(), "{}", p.display());
    }
    println!("{} ensamblados decompilados desde otro grupo de hilos", v.len());
}

/// Misma entrada, misma salida byte a byte, con cualquier número de hilos.
#[test]
fn determinista() {
    let Some(sdk) = comun::sdk() else { return };
    let v = comun::ensamblados(&sdk.join("shared/Microsoft.NETCore.App"));
    for p in v.iter().filter(|p| std::fs::metadata(p).is_ok_and(|m| m.len() < 3_000_000)).step_by(6) {
        let d = std::fs::read(p).unwrap();
        let (a, b) = (lev_dotnet::decompilar(&d).unwrap(), lev_dotnet::decompilar(&d).unwrap());
        let uno = rayon::ThreadPoolBuilder::new().num_threads(1).stack_size(256 << 20).build().unwrap().install(|| lev_dotnet::decompilar_aqui(&d)).unwrap();
        for otra in [b, uno] {
            assert_eq!(a.notas, otra.notas, "{}", p.display());
            assert_eq!(a.archivos.len(), otra.archivos.len(), "{}", p.display());
            for (x, y) in a.archivos.iter().zip(&otra.archivos) {
                assert!(x.ruta == y.ruta && x.texto == y.texto, "{}: {} cambia entre pasadas", p.display(), x.ruta);
            }
        }
    }
}
