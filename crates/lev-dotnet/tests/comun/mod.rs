//! Lo que comparten las pruebas: dónde está el SDK y cómo se listan sus ensamblados.
#![allow(dead_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

/// Carpeta del SDK de .NET (`LEVIATHAN_DOTNET` o la de herramientas del proyecto). Sin ella la prueba se omite con aviso.
pub fn sdk() -> Option<PathBuf> {
    let p = std::env::var_os("LEVIATHAN_DOTNET").map(PathBuf::from).unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../herramientas/dotnet"));
    if p.join("dotnet").is_file() {
        return p.canonicalize().ok();
    }
    eprintln!("AVISO: no hay SDK de .NET en {}; prueba omitida", p.display());
    None
}

pub fn carpeta(n: &str) -> PathBuf {
    let base = std::env::var_os("LEVIATHAN_MUESTRAS").map(PathBuf::from).unwrap_or_else(|| env!("CARGO_TARGET_TMPDIR").into());
    let p = base.join("lev-dotnet").join(n);
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

pub fn dotnet(sdk: &Path) -> Command {
    let casa = std::env::var_os("LEVIATHAN_MUESTRAS").map(PathBuf::from).unwrap_or_else(|| env!("CARGO_TARGET_TMPDIR").into()).join("lev-dotnet/casa");
    std::fs::create_dir_all(&casa).unwrap();
    let mut c = Command::new(sdk.join("dotnet"));
    c.env("DOTNET_CLI_TELEMETRY_OPTOUT", "1").env("DOTNET_NOLOGO", "1").env("DOTNET_CLI_HOME", casa).env("MSBUILDDISABLENODEREUSE", "1");
    c
}

/// Todos los `.dll` bajo una carpeta, en orden.
pub fn ensamblados(p: &Path) -> Vec<PathBuf> {
    let mut v = Vec::new();
    let mut cola = vec![p.to_path_buf()];
    while let Some(d) = cola.pop() {
        for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
            let q = e.path();
            if q.is_symlink() {
                continue;
            }
            if q.is_dir() {
                cola.push(q);
            } else if q.extension().is_some_and(|x| x == "dll") {
                v.push(q);
            }
        }
    }
    v.sort();
    v
}

pub fn escribir(s: &lev_comun::Salida, p: &Path) {
    for f in &s.archivos {
        let q = p.join(&f.ruta);
        std::fs::create_dir_all(q.parent().unwrap()).unwrap();
        std::fs::write(q, &f.texto).unwrap();
    }
}

/// Biblioteca de clases del SDK con ese nombre.
pub fn del_sdk(sdk: &Path, n: &str) -> Option<PathBuf> {
    let v = std::fs::read_dir(sdk.join("sdk")).ok()?.flatten().map(|e| e.path().join(format!("{n}.dll")));
    v.filter(|p| p.is_file()).max()
}

/// Copia un programa de `tests/programas` a una carpeta con su archivo de proyecto.
pub fn proyecto(n: &str, ext: &str, a: &Path) {
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/programas/{n}.{ext}")), a.join(format!("{n}.{ext}"))).unwrap();
    let mas = match ext {
        "cs" => "<LangVersion>latest</LangVersion><AllowUnsafeBlocks>true</AllowUnsafeBlocks></PropertyGroup>".to_string(),
        "vb" => "<RootNamespace></RootNamespace></PropertyGroup>".to_string(),
        _ => format!("<SatelliteResourceLanguages>en</SatelliteResourceLanguages></PropertyGroup><ItemGroup><Compile Include=\"{n}.{ext}\"/></ItemGroup>"),
    };
    std::fs::write(a.join(format!("{n}.{ext}proj")), format!("<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net10.0</TargetFramework>{mas}</Project>")).unwrap();
}

/// Lo decompilado de F# necesita su biblioteca: se le señala la que usó el original.
pub fn con_fsharp(original: &Path, b: &Path) {
    let d = original.join("FSharp.Core.dll");
    if d.is_file() {
        std::fs::write(b.join("Directory.Build.targets"), format!("<Project><ItemGroup><Reference Include=\"FSharp.Core\"><HintPath>{}</HintPath></Reference></ItemGroup></Project>", d.display())).unwrap();
    }
}

pub fn compilar(sdk: &Path, dir: &Path, conf: &str, sal: &Path) {
    let r = dotnet(sdk).current_dir(dir).args(["build", "-c", conf, "-v", "q", "-p:InvariantGlobalization=true", "-o"]).arg(sal).output().unwrap();
    let t = String::from_utf8_lossy(&r.stdout);
    let e: Vec<&str> = t.lines().filter(|l| l.contains("error")).take(20).collect();
    assert!(r.status.success(), "no compila {}:\n{}", dir.display(), e.join("\n"));
}

pub fn ejecutar(sdk: &Path, dll: &Path) -> (Option<i32>, String) {
    let r = dotnet(sdk).arg(dll).output().unwrap();
    (r.status.code(), String::from_utf8_lossy(&r.stdout).into_owned())
}
