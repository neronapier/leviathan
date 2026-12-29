use lev_js::{decompilar, reconocer, GUION, MAPA};
use oxc::{allocator::Allocator, codegen::{Codegen, CodegenOptions}, minifier::{Minifier, MinifierOptions}, parser::Parser, span::SourceType};
use std::path::{Path, PathBuf};
use std::process::Command;

fn minifica(t: &str) -> Option<String> {
    let a = Allocator::default();
    let r = Parser::new(&a, t, SourceType::unambiguous()).parse();
    if r.fatal_error || !r.diagnostics.is_empty() {
        return None;
    }
    let mut p = r.program;
    let s = Minifier::new(MinifierOptions::default()).minify(&a, &mut p).scoping;
    Some(Codegen::new().with_options(CodegenOptions::minify()).with_scoping(s).build(&p).code)
}
fn node(t: &str, nombre: &str) -> String {
    let d = std::env::temp_dir().join(format!("lev_js_{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let f = d.join(format!("{nombre}.js"));
    std::fs::write(&f, t).unwrap();
    let s = Command::new("node").arg(&f).output().expect("hace falta node");
    assert!(s.status.success(), "{nombre}:\n{}\n{}", String::from_utf8_lossy(&s.stderr), &t[..t.len().min(3000)]);
    String::from_utf8(s.stdout).unwrap()
}
fn programa(t: &str) -> String {
    let s = decompilar(t.as_bytes()).unwrap();
    assert!(s.notas.iter().all(|n| n.contains("módulos separados")), "{:?}", s.notas);
    s.archivos[0].texto.clone()
}

#[test]
fn ida_y_vuelta_con_ejecucion() {
    for f in std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programas")).unwrap() {
        let f = f.unwrap().path();
        let n = f.file_stem().unwrap().to_string_lossy().into_owned();
        let t = std::fs::read_to_string(&f).unwrap();
        let m = minifica(&t).unwrap();
        // Todo en una línea: así se trata como minificado aunque no haya pasado por un minificador.
        let sin = { let a = Allocator::default(); let p = Parser::new(&a, &t, SourceType::unambiguous()).parse().program; Codegen::new().with_options(CodegenOptions { minify: true, ..Default::default() }).build(&p).code };
        let bien = node(&t, &format!("{n}_original"));
        for (k, m) in [("min", m), ("junto", sin)] {
            // El minificador puede dar nombre a una función anónima: el original de lo recuperado es el minificado.
            let bien = if k == "min" { node(&m, &format!("{n}_{k}")) } else { bien.clone() };
            let r = programa(&m);
            assert_eq!(node(&r, &format!("{n}_{k}_rec")), bien, "{n} {k}");
            assert!(r.lines().count() * 2 > t.lines().count(), "{n}: {r}");
            if std::env::var("LEV_VER").is_ok() { println!("==== {n} {k}\n{r}"); }
        }
    }
}

const RELLENO: &str = ";/*x*/";
fn junto(t: &str) -> String {
    format!("{t}{}", RELLENO.repeat(60))
}

#[test]
fn nombres_sin_capturas() {
    // `n` querría llamarse `path`, pero otro `path` se usa dentro; `t` querría `total` y ya hay uno en su alcance.
    let t = junto("(function(){var path='fuera';function f(e){var n=e.path;return path+n}function g(e){var{total:t}=e,total=1;return t+total}function h(e){var n=e.valor;return function(valor){return n+valor}}function i(e){var n=e.console;return console===n}console.log(f({path:'dentro'}),g({total:5}),h({valor:3})(4),i({console:1}))})()");
    let r = programa(&t);
    assert_eq!(node(&r, "nombres"), "fueradentro 6 7 false\n", "{r}");
    assert!(r.contains("path_2") && r.contains("total_2") && r.contains("valor_2"), "{r}");
    // Con `eval` directo no se toca ningún nombre.
    let r = programa(&junto("(function(){function f(e){var n=e.valor;return eval('n+1')}console.log(f({valor:1}))})()"));
    assert_eq!(node(&r, "eval"), "2\n", "{r}");
    // Un guion corriente expone sus nombres; `export` también.
    assert!(programa(&junto("var a=b.nombre;function c(e){return e}")).contains("var a = b.nombre"));
    assert!(programa(&junto("export const a=b.nombre;const d=b.otro;console.log(d)")).contains("export const a = b.nombre;\nconst otro = b.otro"));
}

#[test]
fn modulos_de_un_paquete() {
    let w = "(()=>{var e={12:(e,t,n)=>{var r=n(345);t.suma=(e,t)=>r.f(e)+t},345:(e,t)=>{t.f=e=>2*e},7:e=>{e.exports='hola'}},t={};function n(r){var o=t[r];if(void 0!==o)return o.exports;var i=t[r]={exports:{}};return e[r](i,i.exports,n),i.exports}console.log(n(12).suma(3,4),n(7))})();";
    let s = decompilar(w.as_bytes()).unwrap();
    let rutas: Vec<_> = s.archivos.iter().map(|a| a.ruta.as_str()).collect();
    assert_eq!(rutas, ["programa.js", "modulos/12.js", "modulos/345.js", "modulos/7.js"]);
    assert!(s.archivos[1].texto.contains("__webpack_require__(345)") && s.archivos[1].texto.contains("exports.suma"), "{}", s.archivos[1].texto);
    assert!(s.archivos[3].texto.contains("module.exports = \"hola\""), "{}", s.archivos[3].texto);
    assert_eq!(node(&s.archivos[0].texto, "webpack"), node(w, "webpack0"));
    // Listas y tablas de funciones que no son módulos.
    let otras = junto("var a=[(e,t)=>e+t,(e,t,n)=>{n('aviso')},e=>e.type],b={1:(e,t)=>e*t,2:e=>e};console.log(a[0](1,2),b[1](3,4))");
    assert_eq!(decompilar(otras.as_bytes()).unwrap().archivos.len(), 1);
    let lista = "!function(e){var t={};function n(r){if(t[r])return t[r].exports;var o=t[r]={exports:{}};return e[r].call(o.exports,o,o.exports,n),o.exports}n(0)}([function(e,t,n){var r=n(1);console.log(r.x)},function(e,t){t.x=5}]);";
    let s = decompilar(lista.as_bytes()).unwrap();
    assert_eq!(s.archivos.iter().map(|a| a.ruta.as_str()).collect::<Vec<_>>(), ["programa.js", "modulos/0.js", "modulos/1.js"]);
    let b = r#"(function(){function r(e,n,t){function o(i){if(!n[i]){var p=n[i]={exports:{}};e[i][0].call(p.exports,function(r){return o(e[i][1][r])},p,p.exports)}return n[i].exports}for(var u=0;u<t.length;u++)o(t[u]);return o}return r})()({1:[function(e,t,n){console.log(e("./lib/util").doble(4))},{"./lib/util":2}],2:[function(e,t,n){n.doble=function(e){return 2*e}},{}]},{},[1]);"#;
    let s = decompilar(b.as_bytes()).unwrap();
    assert_eq!(s.archivos.iter().map(|a| a.ruta.as_str()).collect::<Vec<_>>(), ["programa.js", "modulos/1.js", "modulos/lib/util_2.js"]);
    assert!(s.archivos[1].texto.contains("require(\"./lib/util\")"));
    assert_eq!(node(&s.archivos[0].texto, "browserify"), "8\n");
    let e = r#"var k=Object.getOwnPropertyNames,c=(r,m)=>()=>(m||(0,r[k(r)[0]])((m={exports:{}}).exports,m),m.exports);var u=c({"src/util.js"(e,t){t.exports={f:e=>e+1}}});console.log(u().f(1));"#;
    let s = decompilar(e.as_bytes()).unwrap();
    assert_eq!(s.archivos[1].ruta, "modulos/src/util.js");
    assert!(s.archivos[1].texto.contains("module.exports = "), "{}", s.archivos[1].texto);
    assert_eq!(node(&s.archivos[0].texto, "esbuild"), "2\n");
}

#[test]
fn mapas_de_fuentes() {
    let m = r#"{"version":3,"sources":["webpack://app/./src/a.ts?1f","webpack://app/../../../etc/b.js","sin.js"],"sourcesContent":["let a: number = 1;\n","b()",null],"names":[],"mappings":"AAAA"}"#;
    assert_eq!(reconocer(m.as_bytes()), Some(MAPA));
    let s = decompilar(m.as_bytes()).unwrap();
    assert_eq!(s.lenguaje, "TypeScript");
    assert_eq!(s.archivos.iter().map(|a| a.ruta.as_str()).collect::<Vec<_>>(), ["app/src/a.ts", "app/etc/b.js"]);
    assert_eq!(s.archivos[0].texto, "let a: number = 1;\n");
    assert!(s.notas.iter().any(|n| n.contains("sin.js")));
    let g = "console.log(1)\n//# sourceMappingURL=data:application/json;charset=utf-8;base64,eyJ2ZXJzaW9uIjozLCJzb3VyY2VzIjpbImEuanMiXSwic291cmNlc0NvbnRlbnQiOlsiY29uc29sZS5sb2coMSkgLy8gb3JpZ2luYWwiXSwibWFwcGluZ3MiOiJBIn0=\n";
    assert_eq!(decompilar(g.as_bytes()).unwrap().archivos[0].texto, "console.log(1) // original");
}

#[test]
fn reconocimiento() {
    for (t, r) in [("console.log(1)", Some(GUION)), ("print(1)", None), ("def f(x):\n  return x === 1", None), ("{\"a\":\"=>\"}", None), ("hola function", None), ("", None), ("#!/usr/bin/env node\nrequire('fs')", Some(GUION)), ("\u{feff}import a from 'a'", Some(GUION)), ("int main(void) { return f(1) === 2; }", None)] {
        assert_eq!(reconocer(t.as_bytes()), r, "{t}");
    }
    // Lo que ya es código fuente se entrega sin tocarlo.
    let t = "// Comentario\nfunction f (a) { return !0 }\nconsole.log( f() )\n";
    assert_eq!(decompilar(t.as_bytes()).unwrap().archivos[0].texto, t);
}

#[test]
fn hostiles() {
    for (a, b) in [("(", ")"), ("[", "]"), ("!", ""), ("a=>", ""), ("typeof ", ""), ("new ", ""), ("a?", ":b"), ("if(a){", "}"), ("if(a);else ", ""), ("{", "}"), ("`${", "}`"), ("function f(){", "}"), ("a+", ""), ("a.", ""), ("-", ""), ("a=", ""), ("{a:", "}"), ("async ()=>", ""), ("a:", ""), ("a[", "]"), ("f(", ")"), ("while(a)", ""), ("a**", ""), ("class A extends ", "{}"), ("\")\"+(", ")"), ("a\n+", "")] {
        for n in [500, 5000, 12_000, 400_000] {
            for antes in ["", "x="] {
                let t = format!("{antes}{}a{};console.log(1)", a.repeat(n), b.repeat(n));
                let _ = reconocer(t.as_bytes());
                let _ = decompilar(t.as_bytes());
            }
        }
    }
    let base = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programas/clases.js")).unwrap();
    let base = minifica(std::str::from_utf8(&base).unwrap()).unwrap().into_bytes();
    let mut z = 1u64;
    let mut n = || { z ^= z << 13; z ^= z >> 7; z ^= z << 17; z };
    for _ in 0..3000 {
        let mut b = base.clone();
        for _ in 0..n() % 4 + 1 {
            let i = n() as usize % b.len();
            match n() % 4 { 0 => b.truncate(i.max(1)), 1 => { b.remove(i); }, 2 => { let j = n() as usize % b.len(); b[i] = b[j] }, _ => b[i] = n() as u8 & 127 }
        }
        if let Err(e) = decompilar(&b) {
            assert!(!e.contains("volver a analizar") && !e.contains("fallo interno"), "{e}\n{}", String::from_utf8_lossy(&b));
        }
    }
}

fn reune(d: &Path, v: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
        let Ok(t) = e.file_type() else { continue };
        if t.is_dir() { reune(&e.path(), v) } else if t.is_file() && e.path().extension().is_some_and(|x| x == "js" || x == "mjs" || x == "cjs") { v.push(e.path()) }
    }
}

/// Minificar lo recuperado debe dar lo mismo que minificar el original: si una regla cambiara el
/// significado, casi siempre se vería aquí. Las diferencias se cuentan y se muestran; no todas son errores.
#[test]
#[ignore = "necesita LEV_CORPUS con carpetas separadas por «:»"]
fn corpus() {
    use rayon::prelude::*;
    let mut v = vec![];
    std::env::var("LEV_CORPUS").unwrap().split(':').for_each(|d| reune(Path::new(d), &mut v));
    v.sort();
    let t0 = std::time::Instant::now();
    let max: usize = std::env::var("LEV_MAX").ok().and_then(|x| x.parse().ok()).unwrap_or(4000);
    let paso = (v.len() / max).max(1);
    let r: Vec<_> = v.par_iter().step_by(paso).filter_map(|f| {
        let t = std::fs::read_to_string(f).ok().filter(|t| t.len() < 6 << 20)?;
        let m = std::thread::scope(|s| std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || minifica(&t)).unwrap().join()).ok()??;
        if m.len() < 200 { return None }
        let t1 = std::time::Instant::now();
        let r = match decompilar(junto(&m).as_bytes()) { Ok(r) => r, Err(e) => return Some((f, m.len(), 0., 2, e)) };
        let seg = t1.elapsed().as_secs_f64();
        let p = &r.archivos[0].texto;
        let otra = std::thread::scope(|s| std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || (minifica(&junto(&m)), minifica(p))).unwrap().join()).unwrap();
        let (Some(a), Some(b)) = otra else { return Some((f, m.len(), seg, 2, "no se vuelve a analizar".into())) };
        if a == b { return Some((f, m.len(), seg, 0, String::new())) }
        // El minificador no siempre elige la misma forma: se comparan también recuperando y minificando las dos otra vez.
        let vuelve = |t: &str| {
            let mut t = t.to_string();
            for _ in 0..3 {
                let r = decompilar(junto(&t).as_bytes()).ok()?.archivos[0].texto.clone();
                t = std::thread::scope(|s| std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || minifica(&r)).unwrap().join()).ok()??;
            }
            Some(t)
        };
        let (Some(a), Some(b)) = (vuelve(&a), vuelve(&b)) else { return Some((f, m.len(), seg, 2, "no se vuelve a analizar".into())) };
        if a == b { return Some((f, m.len(), seg, 3, String::new())) }
        let i = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
        let corta = |s: &str| String::from_utf8_lossy(&s.as_bytes()[i.saturating_sub(60)..s.len().min(i + 60)]).into_owned();
        Some((f, m.len(), seg, 1, format!("\n   {}\n   {}", corta(&a), corta(&b))))
    }).collect();
    let n = |k| r.iter().filter(|x| x.3 == k).count();
    println!("{} archivos, {} MB: iguales {}, iguales tras varias vueltas {}, distintos {}, fallidos {}; {:.1} s de motor, {:?} en total", r.len(), r.iter().map(|x| x.1).sum::<usize>() >> 20, n(0), n(3), n(1), n(2), r.iter().map(|x| x.2).sum::<f64>(), t0.elapsed());
    for x in r.iter().filter(|x| x.3 == 2).chain(r.iter().filter(|x| x.3 == 1)).take(std::env::var("LEV_VER").ok().and_then(|x| x.parse().ok()).unwrap_or(12)) {
        println!("{} {}: {}", x.3, x.0.display(), x.4);
    }
    assert_eq!(n(2), 0);
}
