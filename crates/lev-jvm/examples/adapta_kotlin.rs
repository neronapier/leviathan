//! Adapta un JAR de Kotlin para poder compilar contra él desde Java (solo para las pruebas): quita la marca de
//! sintéticos a los métodos `…$default` y a los constructores con valores por defecto, y da a los nombres que
//! Java no admite (`toString-impl`) el mismo identificador que escribe el decompilador.
//! `cargo run --release --example adapta_kotlin -- <entrada.jar> <salida.jar>`
use lev_jvm::interno::ident;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read, Write};

fn u2(b: &[u8], p: usize) -> usize {
    (b[p] as usize) << 8 | b[p + 1] as usize
}
fn u4(b: &[u8], p: usize) -> usize {
    u2(b, p) << 16 | u2(b, p + 2)
}

fn adaptar(b: &[u8]) -> Vec<u8> {
    let n = u2(b, 8);
    let (mut p, mut i) = (10, 1);
    let mut textos: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
    let mut nombres: BTreeSet<usize> = BTreeSet::new();
    let mut literales: BTreeSet<usize> = BTreeSet::new();
    while i < n {
        let (largo, dos) = match b[p] {
            1 => {
                textos.insert(i, (p, u2(b, p + 1)));
                (3 + u2(b, p + 1), false)
            }
            12 => {
                nombres.insert(u2(b, p + 1));
                (5, false)
            }
            8 => {
                literales.insert(u2(b, p + 1));
                (3, false)
            }
            3 | 4 | 9 | 10 | 11 | 17 | 18 => (5, false),
            5 | 6 => (9, true),
            7 | 16 | 19 | 20 => (3, false),
            15 => (4, false),
            t => panic!("constante {t}"),
        };
        p += largo;
        i += 1 + dos as usize;
    }
    let fin = p;
    let mut o = b.to_vec();
    let texto = |i: usize| String::from_utf8_lossy(&b[textos[&i].0 + 3..textos[&i].0 + 3 + textos[&i].1]).into_owned();
    p += 6;
    p += 2 + 2 * u2(b, p);
    for metodos in [false, true] {
        let k = u2(b, p);
        p += 2;
        for _ in 0..k {
            let (acc, nom, desc) = (u2(b, p), texto(u2(b, p + 2)), texto(u2(b, p + 4)));
            nombres.insert(u2(b, p + 2));
            if metodos && (nom.ends_with("$default") || nom.contains('-') || nom == "<init>" && desc.contains("DefaultConstructorMarker;)")) && acc & 0x40 == 0 {
                o[p] = (acc >> 8) as u8 & !0x10;
            }
            let at = u2(b, p + 6);
            p += 8;
            for _ in 0..at {
                p += 6 + u4(b, p + 2);
            }
        }
    }
    // Las constantes de texto cambian de largo: se copian una a una.
    let mut r = o[..10].to_vec();
    let mut q = 10;
    for (i, (ini, largo)) in &textos {
        r.extend(&o[q..*ini]);
        let t = texto(*i);
        if nombres.contains(i) && !t.starts_with('<') && ident(&t) != t && !literales.contains(i) {
            let t = ident(&t);
            r.push(1);
            r.extend((t.len() as u16).to_be_bytes());
            r.extend(t.as_bytes());
        } else {
            r.extend(&o[*ini..*ini + 3 + largo]);
        }
        q = ini + 3 + largo;
    }
    r.extend(&o[q..fin]);
    r.extend(&o[fin..]);
    r
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut z = zip::ZipArchive::new(std::fs::File::open(&a[1]).unwrap()).unwrap();
    let mut s = zip::ZipWriter::new(std::fs::File::create(&a[2]).unwrap());
    for i in 0..z.len() {
        let mut f = z.by_index(i).unwrap();
        let n = f.name().unwrap().to_string();
        if !n.ends_with(".class") || n.starts_with("META-INF/") {
            continue;
        }
        let mut v = vec![];
        f.read_to_end(&mut v).unwrap();
        s.start_file(n.as_str(), zip::write::SimpleFileOptions::default()).unwrap();
        s.write_all(&adaptar(&v)).unwrap();
    }
    s.finish().unwrap();
}
