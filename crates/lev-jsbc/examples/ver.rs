//! Decompila un archivo y escribe el resultado; las notas van a la salida de error.
fn main() {
    let r = std::env::args().nth(1).expect("falta el archivo");
    #[cfg(feature = "traza")]
    if std::env::args().nth(2).as_deref() == Some("objetos") { return lev_jsbc::volcar(&std::fs::read(r).expect("lectura")) }
    #[cfg(feature = "traza")]
    if std::env::args().nth(2).as_deref() == Some("instrucciones") { return print!("{}", lev_jsbc::instrucciones(&std::fs::read(r).expect("lectura")).expect("instrucciones")) }
    match lev_jsbc::decompilar(&std::fs::read(r).expect("lectura")) {
        Ok(s) => { print!("{}", s.archivos[0].texto); for n in s.notas { eprintln!("nota: {n}") } }
        Err(e) => { eprintln!("error: {e}"); std::process::exit(1) }
    }
}
