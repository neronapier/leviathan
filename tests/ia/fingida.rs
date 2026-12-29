//! Hace de `leviathan-ia` en las pruebas, sin modelo. Lo que hace depende de cómo se llame el modelo que se le da.
use std::io::{BufRead, Write};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let modo = std::path::Path::new(&a[a.iter().position(|x| x == "--modelo").unwrap() + 1]).file_stem().unwrap().to_str().unwrap().to_string();
    if modo == "no_arranca" { eprintln!("no hay memoria para el modelo"); std::process::exit(1) }
    let lenta = modo.starts_with("lenta");
    if a[1] == "mirar" { return println!(r#"{{"donde":"","lento":{lenta},"porque":"{}"}}"#, if lenta { "en la tarjeta gráfica quedan libres 12,2 GB y el modelo necesita 23,7 GB: una parte irá al procesador" } else { "" }) }
    let mut o = std::io::stdout();
    println!(r#"{{"listo":true,"modelo":"{modo}","donde":"{}","lento":{lenta}}}"#, if lenta { "Una y procesador, más lento" } else { "pruebas" });
    let mut n = 0;
    for l in std::io::stdin().lock().lines().map_while(Result::ok) {
        if l.contains("\"cancelar\"") { continue }
        let id = l.split("\"id\":").nth(1).and_then(|t| t.split(',').next()).unwrap_or("0").to_string();
        match &modo[..] {
            "muere" => std::process::exit(3),
            "basura" => println!("esto no es lo que se esperaba"),
            "larga" => loop { if o.write_all(&[b'a'; 65536]).is_err() { return } },
            "cuelga" => std::thread::sleep(std::time::Duration::from_secs(600)),
            "lenta" => for k in 0..8 {
                println!(r#"{{"id":{id},"avance":{{"leido":{},"escritos":{}}}}}"#, (k as f32 / 4.0).min(1.0), if k < 4 { 0 } else { k * 20 });
                std::thread::sleep(std::time::Duration::from_millis(250));
            },
            _ => {}
        }
        let mut v = vec![];
        for h in l.split("\"clase\":\"").skip(1) {
            n += 1;
            v.push(match (h.starts_with("nombre"), &modo[..]) {
                (true, "hostil") => format!(r#"{{"texto":"{}","motivo":"*/ int intruso; /*"}}"#, ["main", "printf", "x; system(1)", "while", "año", "", "a\\nint b", "fun_1", "../../x"][n % 9]),
                (false, "hostil") => r#"{"texto":"Suma los datos */ int intruso; /* sigue \\\\\nint otro; \u202e // fin \\\\"}"#.into(),
                (true, _) if n % 5 == 4 => r#"{"texto":"unknown"}"#.into(),
                (true, _) => format!(r#"{{"texto":"nombre_{}","motivo":"Se ve en el código."}}"#, letras(n)),
                (false, _) => r#"{"texto":"Explica lo que se ve en el código."}"#.into(),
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
