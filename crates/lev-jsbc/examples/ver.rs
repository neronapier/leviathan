//! Decompila un archivo y escribe el resultado; las notas van a la salida de error.
fn main() {
    let r = std::env::args().nth(1).expect("falta el archivo");
    match lev_jsbc::decompilar(&std::fs::read(r).expect("lectura")) {
        Ok(s) => { print!("{}", s.archivos[0].texto); for n in s.notas { eprintln!("nota: {n}") } }
        Err(e) => { eprintln!("error: {e}"); std::process::exit(1) }
    }
}
