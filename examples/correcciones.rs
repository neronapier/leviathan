//! Contraste de la repetición incremental con la completa, en un programa cualquiera:
//! `correcciones <programa> <carpeta> <correcciones> [semilla] [cada cuántas se compara]`
#[path = "../tests/comun/contraste.rs"]
mod contraste;
use contraste::Contraste;
use std::io::Write;

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let n = |k: usize, d: usize| a.get(k).map_or(d, |x| x.parse().unwrap());
    let (veces, semilla, cada) = (n(2, 100), n(3, 1), n(4, 1));
    let dir = std::path::PathBuf::from(&a[1]);
    let _ = std::fs::remove_dir_all(&dir);
    let mut c = Contraste::nuevo(a[0].as_ref(), &dir, Default::default(), semilla as u64);
    let t = std::time::Instant::now();
    let mut ahora = c.abrir(false);
    println!("análisis: {:.2} s, {} calculadas", t.elapsed().as_secs_f32(), ahora.calculadas);
    let (mut pasos, mut malas, mut comparadas) = (vec![], 0, 0);
    for k in 1..=veces {
        let (b, p) = c.corregir(&ahora);
        ahora = b;
        println!("{k}\t{}\t{}\t{:.2}\t{}", p.calculadas, p.miradas, p.segundos, p.que);
        pasos.push(p);
        if k % cada == 0 || k == veces {
            comparadas += 1;
            let d = c.comparar();
            if !d.is_empty() { malas += 1; println!("DISTINTO tras {k}:\n{}", d.iter().take(4).cloned().collect::<Vec<_>>().join("\n")) }
        }
        let _ = std::io::stdout().flush();
    }
    let mut dicho = std::collections::BTreeMap::new();
    for i in contraste::programas(&ahora).iter().flat_map(|x| x.1).flat_map(|i| &i.correcciones) { *dicho.entry(i.split(':').next().unwrap().to_string()).or_insert(0) += 1 }
    println!("al final: {dicho:?}");
    let resumen = |mut v: Vec<f32>| { v.sort_by(f32::total_cmp); (v[v.len() / 2], v[v.len() * 9 / 10], v[v.len() - 1]) };
    println!("calculadas (mediana, 90 %, máximo): {:?}", resumen(pasos.iter().map(|p| p.calculadas as f32).collect()));
    println!("miradas: {:?}", resumen(pasos.iter().map(|p| p.miradas as f32).collect()));
    println!("segundos: {:?}", resumen(pasos.iter().map(|p| p.segundos).collect()));
    println!("{veces} correcciones, {comparadas} comparaciones con el completo, {malas} distintas");
    std::process::exit((malas > 0) as i32);
}
