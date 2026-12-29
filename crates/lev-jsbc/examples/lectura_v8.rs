//! Cadenas del montón de solo lectura de un motor: `lectura_v8 TEXTOS CARPETA [NODE]` (con `--features traza`). Los textos
//! salen del propio binario y, en Electron, también de sus dos instantáneas (archivos separados por comas); `NODE` es lo que compila.
//!
//! La caché solo guarda su página y su desplazamiento. Se prueban como literales todos los textos cortos del binario:
//! los que el motor escribe como referencia dan la tabla `[lectura]` de esa versión.
use std::collections::BTreeSet;
use std::fmt::Write;

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let b: Vec<u8> = a[0].split(',').flat_map(|f| std::fs::read(f).expect("textos")).collect();
    let imp = |c: &u8| (0x20..0x7f).contains(c);
    let mut v: BTreeSet<Vec<u8>> = (0..=255u8).map(|c| char::from(c).to_string().into_bytes()).collect();
    let mut i = 0;
    while i < b.len() {
        if !imp(&b[i]) { i += 1; continue }
        let n = b[i..].iter().take_while(|c| imp(c)).count();
        if (2..=64).contains(&n) { v.insert(b[i..i + n].to_vec()); }
        // Una cadena de V8: longitud y texto.
        if i >= 4 && let l = u32::from_le_bytes([b[i - 4], b[i - 3], b[i - 2], b[i - 1]]) as usize && (2..=n.min(200)).contains(&l) { v.insert(b[i..i + l].to_vec()); }
        i += n;
    }
    // Desde la 15 están también los literales del JavaScript que el motor lleva dentro: se buscan en los tramos largos de texto.
    for t in b.split(|c| !imp(c) && !matches!(c, b'\n' | b'\t')).filter(|t| t.len() > 1000) {
        for (i, q) in t.iter().enumerate().filter(|(_, c)| matches!(c, b'"' | b'\'' | b'`' | b'}')) {
            let mut r = vec![];
            let mut k = i + 1;
            let fin = if *q == b'}' { b'`' } else { *q };
            while let Some(&c) = t.get(k) && r.len() <= 200 {
                if c == fin || fin == b'`' && c == b'$' && t.get(k + 1) == Some(&b'{') { if r.len() > 1 { v.insert(r); } break }
                if c != b'\\' { if c == b'\n' && fin != b'`' { break } r.push(c); k += 1; continue }
                let Some(&e) = t.get(k + 1) else { break };
                k += 2;
                match e {
                    b'n' => r.push(b'\n'), b't' => r.push(b'\t'), b'r' => r.push(b'\r'), b'b' => r.push(8), b'f' => r.push(12), b'v' => r.push(11), b'0' => r.push(0), b'\n' => {}
                    b'x' | b'u' => {
                        let n = if e == b'x' { 2 } else { 4 };
                        let Some(c) = t.get(k..k + n).and_then(|h| std::str::from_utf8(h).ok()).and_then(|h| u32::from_str_radix(h, 16).ok()).and_then(char::from_u32) else { break };
                        r.extend(c.to_string().bytes());
                        k += n;
                    }
                    c => r.push(c),
                }
            }
        }
    }
    let base: Vec<Vec<u8>> = v.iter().filter(|t| t.len() < 40 && t.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_' || *c == b'$')).cloned().collect();
    for t in base { for p in ["get ", "set "] { v.insert([p.as_bytes(), &t].concat()); } }
    let v: Vec<Vec<u8>> = v.into_iter().collect();
    let mut sal = BTreeSet::new();
    let mut suma = None;
    for (k, l) in v.chunks(60_000).enumerate() {
        let mut s = String::from("void [");
        for t in l {
            s.push('"');
            for c in String::from_utf8_lossy(t).chars() { if matches!(c, '"' | '\\') || !(' '..='~').contains(&c) { let _ = write!(s, "\\u{:04x}", c as u32); } else { s.push(c) } }
            s.push_str("\",");
        }
        s.push_str("];");
        let (js, jsc) = (format!("{}/{k}.js", a[1]), format!("{}/{k}.jsc", a[1]));
        std::fs::write(&js, s).unwrap();
        let g = "const v=require('vm'),f=require('fs');f.writeFileSync(process.argv[2],new v.Script(f.readFileSync(process.argv[1],'utf8')).createCachedData())";
        assert!(std::process::Command::new(a.get(2).map_or(&a[0], |x| x)).args(["-e", g, &js, &jsc]).status().unwrap().success());
        let c = std::fs::read(&jsc).unwrap();
        let (s, vistas) = lev_jsbc::lecturas(&c).expect("caché");
        suma = s;
        for (i, p, d) in vistas { sal.insert((p, d, String::from_utf8(l[i].clone()).unwrap())); }
    }
    println!("[lectura]");
    if let Some(s) = suma { println!("suma\t{s}") }
    for (p, d, t) in sal { println!("{p}\t{d}\t\"{}", t.chars().map(|c| if c == '\\' { "\\\\".into() } else if (c as u32) < 0x20 { format!("\\x{:02x}", c as u32) } else { c.to_string() }).collect::<String>()) }
}
