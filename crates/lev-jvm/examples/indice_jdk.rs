//! Genera los índices de firmas a partir de clases extraídas:
//! `cargo run --release --example indice_jdk -- <módulos del JDK> src/jdk25.idx java/ javax/ org/w3c/ org/xml/ org/ietf/ com/sun/net/httpserver/ sun/misc/`
//! `cargo run --release --example indice_jdk -- <kotlin-stdlib> src/kotlin.idx kotlin/`
use lev_jvm::interno::{a_desc, acc, leer, Tipo};
use std::io::Write;

fn recorrer(d: &std::path::Path, v: &mut Vec<std::path::PathBuf>) {
    for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            recorrer(&p, v);
        } else if p.extension().is_some_and(|x| x == "class") {
            v.push(p);
        }
    }
}

fn d(t: &Tipo) -> String {
    let mut s = String::new();
    a_desc(t, &mut s);
    s
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut v = vec![];
    recorrer(a[1].as_ref(), &mut v);
    let mut clases = std::collections::BTreeMap::new();
    for p in v {
        let Ok(c) = leer(&std::fs::read(&p).unwrap()) else { continue };
        let n = c.nombre.to_string();
        let ok = a[3..].iter().any(|x| n.starts_with(x.as_str()));
        let anonima = c.encierra.is_some();
        if ok && !anonima && !c.es(acc::SYNTHETIC) {
            clases.insert(n, c);
        }
    }
    let mut o = String::new();
    for (n, c) in &clases {
        let firma = c.firma.as_deref().map(String::from).unwrap_or_else(|| {
            let mut s = format!("L{};", c.superc.as_deref().unwrap_or("java/lang/Object"));
            c.interfaces.iter().for_each(|i| s += &format!("L{i};"));
            s
        });
        let yo = c.info_interna();
        let (ext, simple) = match yo {
            Some(i) if i.externa.is_some() && i.simple.is_some() => (i.externa.clone().unwrap().to_string(), i.simple.clone().unwrap().to_string()),
            _ => ("-".into(), "-".into()),
        };
        let est = yo.is_none_or(|i| i.acceso & (acc::STATIC | acc::INTERFACE) != 0) as u8;
        let acceso = yo.map(|i| i.acceso).unwrap_or(c.acceso);
        o += &format!("C {n} {acceso:x} {firma} {ext} {simple} {est} {}\n", c.permitidas.join(","));
        for f in &c.campos {
            if f.acceso & (acc::PUBLIC | acc::PROTECTED) != 0 && !f.es(acc::SYNTHETIC) {
                o += &format!("F {} {} {} {:x}\n", f.nombre, d(&f.desc), f.firma.as_deref().unwrap_or("-"), f.acceso);
            }
        }
        for m in &c.metodos {
            if m.acceso & (acc::PUBLIC | acc::PROTECTED) != 0 && (!m.es(acc::SYNTHETIC) || m.nombre.ends_with("$default")) && &*m.nombre != "<clinit>" {
                o += &format!("M {} {} {} {:x} {}\n", m.nombre, m.desc, m.firma.as_deref().unwrap_or("-"), m.acceso, m.lanza.join(","));
            }
        }
        for i in &c.internas {
            if i.externa.as_ref() == Some(&c.nombre.0) && i.acceso & acc::SYNTHETIC == 0 {
                if let Some(s) = &i.simple {
                    o += &format!("I {s} {}\n", i.nombre);
                }
            }
        }
    }
    let mut e = flate2::write::DeflateEncoder::new(vec![], flate2::Compression::best());
    e.write_all(o.as_bytes()).unwrap();
    let b = e.finish().unwrap();
    println!("{} clases, {} bytes, {} comprimidos", clases.len(), o.len(), b.len());
    std::fs::write(&a[2], b).unwrap();
}
