//! Hace de `leviathan-ia` en las pruebas, sin modelo. Lo que hace depende de cómo se llame el modelo que se le da.
use std::io::{BufRead, Write};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.get(1).map(String::as_str) == Some("modelos") {
        println!(r#"[{{"id":"uno","nombre":"Uno","autor":"Autor","licencia":"Apache-2.0","url":"https://ejemplo.invalid/uno","archivo":"uno.gguf","bytes":5000000000,"sha256":"00"}}]"#);
        return;
    }
    if a.get(1).map(String::as_str) == Some("descargar") {
        println!(r#"{{"hecho":1000,"total":4000}}"#);
        let r = std::path::Path::new(&a[3]).join("uno.gguf");
        std::fs::write(&r, "GGUF, de mentira").unwrap();
        println!(r#"{{"archivo":{:?}}}"#, r.to_str().unwrap());
        return;
    }
    let modo = std::path::Path::new(&a[3]).file_stem().unwrap().to_str().unwrap().to_string();
    if modo == "no_arranca" { eprintln!("no hay memoria para el modelo"); std::process::exit(1) }
    let mut o = std::io::stdout();
    println!(r#"{{"listo":true,"donde":"pruebas"}}"#);
    let mut n = 0;
    for l in std::io::stdin().lock().lines().map_while(Result::ok) {
        let id = l.split("\"id\":").nth(1).and_then(|t| t.split(',').next()).unwrap_or("0").to_string();
        match &modo[..] {
            "muere" => std::process::exit(3),
            "basura" => println!("esto no es lo que se esperaba"),
            "larga" => loop { if o.write_all(&[b'a'; 65536]).is_err() { return } },
            "cuelga" => std::thread::sleep(std::time::Duration::from_secs(600)),
            "lenta" => std::thread::sleep(std::time::Duration::from_millis(400)),
            _ => {}
        }
        let mut v = vec![];
        for h in l.split("\"clase\":\"").skip(1) {
            n += 1;
            v.push(match (h.starts_with("nombre"), &modo[..]) {
                (true, "hostil") => format!(r#"{{"texto":"{}","confianza":{}}}"#, ["main", "printf", "x; system(1)", "while", "año", "", "a\\nint b", "fun_1", "../../x"][n % 9], if n % 2 == 0 { "1e300" } else { "0.99" }),
                (false, "hostil") => r#"{"texto":"Suma los datos */ int intruso; /* sigue \\\\\nint otro; \u202e // fin \\\\","confianza":0.9}"#.into(),
                (true, _) => format!(r#"{{"texto":"nombre_{}","confianza":{}}}"#, letras(n), if n % 5 == 4 { 0.2 } else { 0.9 }),
                (false, _) => r#"{"texto":"Explica lo que se ve en el código.","confianza":0.8}"#.into(),
            });
        }
        println!(r#"{{"id":{id},"huecos":[{}]}}"#, v.join(","));
    }
}
fn letras(mut n: usize) -> String {
    let mut s = String::new();
    while n > 0 { s.push((b'a' + (n % 26) as u8) as char); n /= 26 }
    s
}
