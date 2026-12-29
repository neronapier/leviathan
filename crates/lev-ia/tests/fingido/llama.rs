//! Hace de `llama-server` en las pruebas. Lo que hace depende de cómo se llame el modelo que se le da.
use std::io::{Read, Write};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
static VECES: AtomicU32 = AtomicU32::new(0);

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let dice = |n: &str| a.iter().position(|x| x == n).map(|k| a[k + 1].clone());
    if a.iter().any(|x| x == "--list-devices") { println!("Available devices:\n  CUDA0: Una tarjeta (32148 MiB, 29973 MiB free)"); return }
    let modelo = dice("--model").unwrap();
    std::fs::write(format!("{modelo}.pid"), format!("{}\n{}\n{:?}", std::process::id(), a[1..].join(" "), std::env::vars().filter(|v| v.0.starts_with("LLAMA_")).map(|v| v.0).collect::<Vec<_>>())).unwrap();
    let modo = std::path::Path::new(&modelo).file_stem().unwrap().to_str().unwrap().to_string();
    if modo == "no_carga" { eprintln!("0.1 I cargando\n0.2 E unknown model architecture: 'rara'\n0.3 I adios"); std::process::exit(1) }
    let clave = format!("Bearer {}", std::env::var("LLAMA_API_KEY").unwrap());
    let s = std::net::TcpListener::bind(format!("127.0.0.1:{}", dice("--port").unwrap())).unwrap();
    for c in s.incoming().flatten() {
        let (modo, clave) = (modo.clone(), clave.clone());
        std::thread::spawn(move || atender(c, &modo, &clave));
    }
}
fn atender(mut c: std::net::TcpStream, modo: &str, clave: &str) {
    let (mut b, mut t) = (vec![], [0; 4096]);
    let k = loop {
        if let Some(k) = b.windows(4).position(|w| w == b"\r\n\r\n") { break k }
        match c.read(&mut t) { Ok(n) if n > 0 => b.extend(&t[..n]), _ => return }
    };
    let cabeza = String::from_utf8_lossy(&b[..k]).into_owned();
    let largo: usize = cabeza.lines().find_map(|l| l.strip_prefix("Content-Length: ")).unwrap().parse().unwrap();
    while b.len() < k + 4 + largo { match c.read(&mut t) { Ok(n) if n > 0 => b.extend(&t[..n]), _ => return } }
    let cuerpo = String::from_utf8_lossy(&b[k + 4..]).into_owned();
    let mut di = |estado: &str, r: &str| { let _ = write!(c, "HTTP/1.1 {estado}\r\nContent-Length: {}\r\n\r\n{r}", r.len()); };
    if cabeza.starts_with("GET /health") { return if VECES.fetch_add(1, Relaxed) < 2 { di("503 No", "{}") } else { di("200 OK", r#"{"status":"ok"}"#) } }
    if !cabeza.lines().any(|l| l.strip_prefix("Authorization: ") == Some(clave)) { return di("401 No", "{}") }
    for x in [r#""type":"json_schema""#, r#""stream":false"#, r#""reasoning_effort":"low""#, r#""reasoning_budget_tokens":50"#, r#""max_tokens":198"#] { if !cuerpo.contains(x) { return di("400 No", &format!(r#"{{"error":{{"message":"falta {}"}}}}"#, x.replace('"', "'"))) } }
    let dice = |t: &str, fin: &str| format!(r#"{{"choices":[{{"finish_reason":"{fin}","message":{{"content":"{t}","reasoning_content":"pienso"}}}}],"usage":{{"prompt_tokens":7,"completion_tokens":9}}}}"#);
    match modo {
        "lenta" => std::thread::sleep(std::time::Duration::from_secs(30)),
        "redirige" => return di("307 Alli\r\nLocation: http://ejemplo.invalid/", ""),
        "muere" => std::process::exit(3),
        "corta" => return di("200 OK", &dice("{\\\"a\\\":", "length")),
        "libre" => return di("200 OK", &dice("lo que me parece", "stop")),
        "error" => return di("500 No", r#"{"error":{"message":"algo va mal"}}"#),
        _ => {}
    }
    di("200 OK", &dice("{\\\"a\\\":\\\"hola\\\"}", "stop"));
}
