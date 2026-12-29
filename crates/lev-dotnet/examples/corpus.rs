//! Recorre carpetas de ensamblados y resume métodos recuperados, fallidos, motivos y tiempo.
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

fn buscar(p: &Path, v: &mut Vec<PathBuf>) {
    if p.is_file() {
        return v.push(p.into());
    }
    for e in std::fs::read_dir(p).into_iter().flatten().flatten() {
        let q = e.path();
        if q.is_symlink() {
            continue;
        }
        if q.is_dir() {
            buscar(&q, v);
        } else if q.extension().is_some_and(|x| x == "dll" || x == "exe") {
            v.push(q);
        }
    }
}

fn main() {
    let mut v = Vec::new();
    let detalle = std::env::var("DETALLE").ok();
    std::env::args().skip(1).for_each(|a| buscar(Path::new(&a), &mut v));
    v.sort();
    let t = std::time::Instant::now();
    let (mut n, mut m, mut mal, mut gotos, mut no) = (0, 0, 0, 0, 0);
    let mut motivos: BTreeMap<String, usize> = BTreeMap::new();
    let mut lentos = Vec::new();
    for p in &v {
        let d = std::fs::read(p).unwrap();
        let t = std::time::Instant::now();
        match lev_dotnet::decompilar_con_cifras(&d) {
            Err(_) => no += 1,
            Ok((s, c)) => {
                n += 1;
                m += c.metodos;
                mal += c.fallidos;
                gotos += c.gotos;
                lentos.push((t.elapsed(), p.file_name().unwrap().to_string_lossy().to_string(), c.metodos));
                for x in &s.notas {
                    let k = if let Some(i) = x.find("sin traducir (") {
                        x[i..].to_string()
                    } else if let Some((_, r)) = x.split_once(": ") {
                        format!("nota: {}", r.split(" en ").next().unwrap_or(""))
                    } else {
                        continue;
                    };
                    if detalle.as_ref().is_some_and(|d| k.contains(d.as_str())) {
                        println!("{} {x}", p.file_name().unwrap().to_string_lossy());
                    }
                    *motivos.entry(k.chars().map(|c| if c.is_ascii_digit() { '#' } else { c }).take(140).collect()).or_default() += 1;
                }
            }
        }
    }
    println!("{n} ensamblados ({no} rechazados), {m} métodos, {mal} sin traducir ({:.3} %), {gotos} goto, {:?}", 100.0 * mal as f64 / m.max(1) as f64, t.elapsed());
    println!("método más costoso: {} pasos de {}", lev_dotnet::pasos::MAS_CARO.load(std::sync::atomic::Ordering::Relaxed), lev_dotnet::pasos::MAXIMO);
    let mut w: Vec<_> = motivos.into_iter().collect();
    w.sort_by_key(|x| std::cmp::Reverse(x.1));
    w.iter().take(45).for_each(|x| println!("{:7} {}", x.1, x.0));
    lentos.sort_by_key(|x| std::cmp::Reverse(x.0));
    lentos.iter().take(5).for_each(|x| println!("{:?} {} {}", x.0, x.1, x.2));
}
