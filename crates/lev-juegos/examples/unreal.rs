//! unreal CARPETA SALIDA TEXTO…: extrae solo los archivos cuya ruta contiene alguno de los textos («*» todos), y dice cuánto tarda.
//! Con SOLO=.glb,.json escribe únicamente lo que acaba así.
fn main() {
    let v: Vec<String> = std::env::args().skip(1).collect();
    let t = std::time::Instant::now();
    let a = lev_juegos::Carpeta::abrir(v[0].as_ref()).unwrap();
    let mut inf = lev_juegos::Informe::default();
    let solo = std::env::var("SOLO").unwrap_or_default();
    let (mut n, mut total) = (0, 0);
    let mut dentro = std::time::Duration::ZERO;
    lev_juegos::unreal::algunos(&a, &|r| v[2..].iter().any(|x| x == "*" || r.contains(&**x)), &mut inf, &mut |e| {
        let t = std::time::Instant::now();
        (n, total) = (n + 1, total + e.datos.len());
        if v[1] != "-" && solo.split(',').any(|x| e.ruta.ends_with(x)) {
            let d = std::path::Path::new(&v[1]).join(&e.ruta);
            std::fs::create_dir_all(d.parent().unwrap()).unwrap();
            std::fs::write(d, e.datos).unwrap();
        }
        dentro += t.elapsed();
    });
    inf.notas.iter().for_each(|n| println!("nota: {n}"));
    println!("{n} archivos, {} MB, {:.1} s ({:.1} al escribir)", total >> 20, t.elapsed().as_secs_f32(), dentro.as_secs_f32());
}
