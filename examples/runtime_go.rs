//! Vuelve a escribir `src/go_runtime.tsv`: la lista de funciones y su explicación son propias y se conservan; la firma de
//! cada una se copia de las fuentes de Go (https://go.dev/dl, licencia BSD-3-Clause):
//! `cargo run --release --example runtime_go -- <carpeta de Go>/src/runtime src/go_runtime.tsv`
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut rutas: Vec<_> = std::fs::read_dir(&a[1]).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "go")).collect();
    rutas.sort();
    let fuentes: Vec<String> = rutas.iter().map(|p| std::fs::read_to_string(p).unwrap()).collect();
    let antes = std::fs::read_to_string(&a[2]).unwrap();
    let (mut o, mut cambian) = (String::new(), 0);
    for l in antes.lines() {
        let mut c = l.split('\t');
        let (Some(n), Some(vieja), Some(que)) = (c.next(), c.next(), c.next()) else { panic!("línea sin tres campos: {l}") };
        let cabeza = format!("func {}(", n.strip_prefix("runtime.").unwrap());
        let f = fuentes.iter().flat_map(|t| t.lines()).find(|l| l.starts_with(&cabeza)).unwrap_or_else(|| panic!("{n} no está en estas fuentes"));
        let f = f["func ".len()..].split(" {").next().unwrap().split("//").next().unwrap().trim_end();
        cambian += (f != vieja) as usize;
        o += &format!("{n}\t{f}\t{que}\n");
    }
    println!("{} funciones, {cambian} firmas distintas", o.lines().count());
    std::fs::write(&a[2], o).unwrap();
}
