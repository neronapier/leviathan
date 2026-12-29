//! Lenguajes cuyo motor ya entrega archivos: se conserva su organización, se relacionan y se añade el archivo de compilación.
use crate::emitir::nombre_proyecto;
use crate::material::*;
use crate::proyecto::*;
use crate::rutas::Rutas;
use crate::texto::{piezas, Pieza};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::collections::BTreeSet;

fn ext(r: &str) -> &str {
    r.rsplit('/').next().and_then(|n| n.rsplit_once('.')).map_or("", |x| x.1)
}
fn tronco(r: &str) -> &str {
    let n = r.rsplit('/').next().unwrap_or(r);
    n.rsplit_once('.').map_or(n, |x| x.0)
}

/// Rutas que un archivo de Python, JavaScript o Lua pide, sin extensión.
fn pedidas(leng: &str, ruta: &str, t: &str) -> Vec<String> {
    let dir: Vec<&str> = { let mut v: Vec<&str> = ruta.split('/').collect(); v.pop(); v };
    let mut r = vec![];
    let entre = |s: &str| { let q = s.find(['"', '\''])?; let c = s.as_bytes()[q] as char; let z = &s[q + 1..]; Some(z[..z.find(c)?].to_string()) };
    let relativa = |s: &str| {
        let mut d: Vec<String> = dir.iter().map(|x| x.to_string()).collect();
        for p in s.split('/') { match p { "" | "." => {} ".." => { d.pop(); } p => d.push(p.into()) } }
        d.join("/")
    };
    for l in t.lines() {
        let l = l.trim_start();
        match leng {
            "python" => {
                let (m, cosas) = if let Some(x) = l.strip_prefix("from ") { let (m, c) = x.split_once(" import ").unwrap_or((x, "")); (m.trim(), c) } else if let Some(x) = l.strip_prefix("import ") {
                    r.extend(x.split(',').map(|m| m.split_whitespace().next().unwrap_or("").replace('.', "/")));
                    continue;
                } else { continue };
                let n = m.bytes().take_while(|c| *c == b'.').count();
                let base = if n > 0 { let mut d = dir.clone(); d.truncate(d.len().saturating_sub(n - 1)); d.join("/") } else { String::new() };
                let m = [base, m[n..].replace('.', "/")].into_iter().filter(|x| !x.is_empty()).collect::<Vec<_>>().join("/");
                r.extend(cosas.split(',').filter_map(|c| c.trim_matches(['(', ')', ' ']).split_whitespace().next()).map(|c| format!("{m}/{c}")));
                r.push(m);
            }
            "lua" => for (k, _) in l.match_indices("require") { if let Some(s) = entre(&l[k..]) { r.push(s.replace('.', "/")) } },
            _ => for m in ["require(", " from ", "import "] {
                if let Some(k) = l.find(m) && let Some(s) = entre(&l[k + m.len() - 1..]) && s.starts_with('.') {
                    let s = relativa(&s);
                    r.push(s.rsplit_once('.').filter(|x| matches!(x.1, "js" | "ts" | "mjs" | "cjs" | "jsx" | "tsx")).map_or(s.clone(), |x| x.0.into()));
                }
            },
        }
    }
    r
}

pub fn relacionar(u: &Unidad, n: u32) -> Vec<(u32, u32, u32)> {
    let leng = u.lenguaje.as_str();
    let mut por: FxHashMap<&str, Vec<u32>> = FxHashMap::default();
    let nominal = matches!(leng, "java" | "kotlin" | "c#" | "csharp" | "scala" | "groovy" | "vb" | "f#" | "swift" | "dart");
    for (k, a) in u.archivos.iter().enumerate().filter(|a| !ext(&a.1.ruta).is_empty()) {
        let c = if nominal { tronco(&a.ruta) } else {
            let s = a.ruta.rsplit_once('.').map_or(a.ruta.as_str(), |x| x.0);
            s.strip_suffix("/__init__").or(s.strip_suffix("/index")).unwrap_or(s)
        };
        por.entry(c).or_default().push(k as u32);
    }
    let mut r: Vec<_> = u.archivos.par_iter().enumerate().flat_map_iter(|(k, a)| {
        // Un nombre que llevan varios archivos no identifica a ninguno.
        let uno = |s: &str| match por.get(s).map(|v| &v[..]) { Some([x]) if *x != k as u32 => Some(*x), _ => None };
        let v: BTreeSet<u32> = if nominal {
            piezas(&a.texto).into_iter().filter(|p| p.0 == Pieza::Nombre).filter_map(|p| uno(&a.texto[p.1])).collect()
        } else { pedidas(leng, &a.ruta, &a.texto).iter().filter_map(|s| uno(s)).collect() };
        v.into_iter().map(move |x| (n, k as u32, x)).collect::<Vec<_>>()
    }).collect();
    r.par_sort_unstable();
    r
}

/// Archivos que entran por sí mismos en ejecución.
fn entradas(u: &Unidad) -> Vec<(usize, &'static str)> {
    let marca: &[&str] = match u.lenguaje.as_str() {
        "java" => &["public static void main(String", "static void main(String"],
        "kotlin" => &["fun main("],
        "c#" | "csharp" => &["static void Main(", "static int Main(", "static async Task Main(", "static async Task<int> Main("],
        "python" => &["if __name__ == '__main__'", "if __name__ == \"__main__\""],
        "go" => &["func main()"],
        "rust" => &["fn main()"],
        _ => &[],
    };
    u.archivos.par_iter().enumerate().filter_map(|(k, a)| marca.iter().find(|m| a.texto.contains(**m)).map(|m| (k, *m))).collect()
}

pub fn emitir(u: &Unidad, n: u32, raiz: &str, rutas: &mut Rutas, conc: &mut Vec<Conclusion>, notas: &mut Vec<String>) -> Vec<(String, String)> {
    let nom = nombre_proyecto(&u.nombre);
    let hay = |f: &dyn Fn(&str) -> bool| u.archivos.iter().any(|a| f(a.ruta.rsplit('/').next().unwrap_or(&a.ruta)));
    let con_src = u.archivos.iter().any(|a| a.ruta.starts_with("src/"));
    let maven = u.lenguaje == "java" && !con_src && !hay(&|f| matches!(f, "pom.xml" | "build.gradle" | "build.gradle.kts"));
    let ent = entradas(u);
    for (k, m) in ent.iter().take(20) {
        conc.push(Conclusion { sujeto: Sujeto::Unidad(n), tema: Tema::Proposito, texto: format!("{} es un punto de entrada", u.archivos[*k].ruta), certeza: Certeza::Hecho, evidencia: vec![Evidencia::de(format!("contiene «{m}»"))] });
    }
    let mut cambios = 0;
    let mut r: Vec<(String, String)> = u.archivos.iter().map(|a| {
        let pre = if !maven { "" } else if ext(&a.ruta) == "java" { "src/main/java/" } else { "src/main/resources/" };
        let pide = format!("{raiz}{pre}{}", a.ruta);
        let da = rutas.unica(&pide);
        cambios += (da != pide) as usize;
        (da, a.texto.clone())
    }).collect();
    if cambios > 0 { notas.push(format!("{cambios} archivos de {} cambian de ruta porque la original no era válida o se repetía.", u.nombre)) }
    let exe = !ent.is_empty();
    let nuevo: Option<(String, String)> = match u.lenguaje.as_str() {
        "java" if maven => Some(("pom.xml".into(), format!("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<project xmlns=\"http://maven.apache.org/POM/4.0.0\">\n  <modelVersion>4.0.0</modelVersion>\n  <groupId>recuperado</groupId>\n  <artifactId>{nom}</artifactId>\n  <version>0</version>\n  <properties>\n    <maven.compiler.release>21</maven.compiler.release>\n    <project.build.sourceEncoding>UTF-8</project.build.sourceEncoding>\n  </properties>\n</project>\n"))),
        "kotlin" if !hay(&|f| f.starts_with("build.gradle") || f == "pom.xml") => Some(("build.gradle.kts".into(), "plugins {\n    kotlin(\"jvm\") version \"2.2.0\"\n}\n\nrepositories {\n    mavenCentral()\n}\n\nsourceSets.main {\n    kotlin.srcDir(\".\")\n}\n".into())),
        "c#" | "csharp" if !hay(&|f| f.ends_with(".csproj")) => Some((format!("{nom}.csproj"), format!("<Project Sdk=\"Microsoft.NET.Sdk\">\n  <PropertyGroup>\n    <TargetFramework>net8.0</TargetFramework>\n    <OutputType>{}</OutputType>\n    <AllowUnsafeBlocks>true</AllowUnsafeBlocks>\n    <GenerateAssemblyInfo>false</GenerateAssemblyInfo>\n  </PropertyGroup>\n</Project>\n", if exe { "Exe" } else { "Library" }))),
        "python" if !hay(&|f| f == "pyproject.toml" || f == "setup.py") => Some(("pyproject.toml".into(), format!("[project]\nname = \"{nom}\"\nversion = \"0\"\n"))),
        "javascript" | "typescript" if !hay(&|f| f == "package.json") => Some(("package.json".into(), format!("{{\n  \"name\": \"{nom}\",\n  \"version\": \"0.0.0\",\n  \"private\": true\n}}\n"))),
        "go" if !hay(&|f| f == "go.mod") => Some(("go.mod".into(), format!("module {nom}\n\ngo 1.22\n"))),
        "rust" if !hay(&|f| f == "Cargo.toml") => Some(("Cargo.toml".into(), format!("[package]\nname = \"{nom}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n"))),
        "java" | "kotlin" | "c#" | "csharp" | "python" | "javascript" | "typescript" | "go" | "rust" => None,
        l => { notas.push(format!("No se genera archivo de compilación para {} (lenguaje «{l}»).", u.nombre)); None }
    };
    if let Some((f, t)) = nuevo {
        notas.push(format!("{f} se ha generado: la versión del lenguaje es un valor habitual y las dependencias externas no figuran, porque el material no las indica."));
        r.push((rutas.unica(&format!("{raiz}{f}")), t));
    }
    r
}
