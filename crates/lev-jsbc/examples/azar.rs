//! Escribe un programa JavaScript al azar: `azar SEMILLA [clases] [asinc]`.
#[path = "../tests/comun/azar.rs"]
mod azar;

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let hay = |t: &str| a.iter().any(|x| x == t);
    print!("{}", azar::programa(a.first().and_then(|s| s.parse().ok()).unwrap_or(1), hay("clases"), hay("asinc")));
}
