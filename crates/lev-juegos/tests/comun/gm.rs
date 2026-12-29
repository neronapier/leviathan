//! Ensamblador mínimo de GameMaker para las pruebas: escribe un FORM con CODE, VARI y FUNC.
#![allow(dead_code)]
use std::collections::BTreeMap;

pub struct Codigo {
    pub nombre: &'static str,
    /// Una instrucción por línea; `x:` marca un destino.
    pub texto: &'static str,
}
fn tipo(c: &str) -> u32 {
    match c { "d" => 0, "i" => 2, "b" => 4, "v" => 5, "s" => 6, "e" => 15, _ => panic!("tipo {c}") }
}
/// Datos del juego con la versión de código dada (14, 15 o 17).
pub fn juego(version: u8, codigos: &[Codigo], extra: &[(&[u8; 4], Vec<u8>)]) -> Vec<u8> {
    let viejo = version < 15;
    // Textos: primero todos los que se citan.
    let mut textos: Vec<String> = vec!["Prueba".into()];
    let mut t = |s: &str| textos.iter().position(|x| x == s).unwrap_or_else(|| { textos.push(s.into()); textos.len() - 1 });
    let mut cuerpos: Vec<Vec<u8>> = vec![];
    // Citas de cada variable y función: (código, posición de la instrucción).
    let mut vars: BTreeMap<(String, i32), Vec<(usize, usize, u32)>> = BTreeMap::new();
    let mut funs: BTreeMap<String, Vec<(usize, usize, u32)>> = BTreeMap::new();
    for (k, c) in codigos.iter().enumerate() {
        t(c.nombre);
        let ls: Vec<Vec<&str>> = c.texto.lines().map(|l| l.trim()).filter(|l| !l.is_empty()).map(|l| l.splitn(2, ' ').collect()).collect();
        let largo = |l: &[&str]| match l[0] { "push.v" | "push.s" | "call" => 8, x if x.starts_with("pop.") => 8, x if x.ends_with(':') => 0, _ => 4 };
        let mut marcas = BTreeMap::new();
        let mut p = 0;
        for l in &ls {
            if let Some(m) = l[0].strip_suffix(':') { marcas.insert(m, p); }
            p += largo(l);
        }
        let mut o: Vec<u8> = vec![];
        for l in &ls {
            let a = l.get(1).copied().unwrap_or("");
            let partes: Vec<&str> = l[0].split('.').collect();
            let par = |i: usize| partes.get(i).map_or(0, |x| tipo(x));
            let pos = o.len();
            let mut w = |x: u32| o.extend(x.to_le_bytes());
            let salto = |c: u32| c << 24 | (((marcas[a] as i64 - pos as i64) / 4) as u32 & if viejo { 0xff_ffff } else { 0x7f_ffff });
            let mut variable = |cod: u32, w: &mut dyn FnMut(u32)| {
                let (d, n) = a.split_once(' ').unwrap();
                let d: i32 = d.parse().unwrap();
                t(n);
                w(cod | d as u32 & 0xffff);
                w(0);
                vars.entry((n.into(), d)).or_default().push((k, pos, 0xa000_0000));
            };
            match partes[0] {
                x if x.ends_with(':') => {}
                "conv" => w((if viejo { 3 } else { 7 }) << 24 | (par(2) << 4 | par(1)) << 16),
                "add" | "sub" | "mul" => w(match partes[0] { "add" => 12, "sub" => 13, _ => 8 } - if viejo { 4 } else { 0 } << 24 | (par(1) << 4 | par(2)) << 16),
                "cmp" => {
                    let n = ["<", "<=", "==", "!=", ">=", ">"].iter().position(|x| *x == a).unwrap() as u32;
                    w(if viejo { 0x11 + n << 24 } else { 0x15 << 24 | n + 1 << 8 } | (par(1) << 4 | par(2)) << 16)
                }
                "push" if partes[1] == "e" => w(if viejo { 0xc00f_0000 } else { 0x840f_0000 } | a.parse::<i16>().unwrap() as u16 as u32),
                "push" if partes[1] == "s" => { w(0xc006_0000); w(t(a) as u32) }
                "push" => variable(0xc005_0000, &mut w),
                "pop" => variable((if viejo { 0x41 } else { 0x45 }) << 24 | (tipo(partes[2]) << 4 | par(1)) << 16, &mut w),
                "dup" => w((if viejo { 0x82 } else { 0x86 }) << 24 | par(1) << 16),
                "ret" => w((if viejo { 0x9d } else { 0x9c }) << 24 | 5 << 16),
                "exit" => w((if viejo { 0x9e } else { 0x9d }) << 24 | 2 << 16),
                "popz" => w((if viejo { 0x9f } else { 0x9e }) << 24 | 5 << 16),
                "b" => w(salto(if viejo { 0xb7 } else { 0xb6 })),
                "bt" => w(salto(if viejo { 0xb8 } else { 0xb7 })),
                "bf" => w(salto(if viejo { 0xb9 } else { 0xb8 })),
                "pushenv" => w(salto(if viejo { 0xbb } else { 0xba })),
                "popenv" => w(salto(if viejo { 0xbc } else { 0xbb })),
                "call" => {
                    let (n, f) = a.split_once(' ').unwrap();
                    t(f);
                    w((if viejo { 0xda } else { 0xd9 }) << 24 | 2 << 16 | n.parse::<u32>().unwrap());
                    w(0);
                    funs.entry(f.into()).or_default().push((k, pos, 0));
                }
                x => panic!("{x}"),
            }
        }
        cuerpos.push(o);
    }
    let u = |v: &[u32]| v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    // GEN8 ocupa 60 bytes y STRG va detrás.
    let strg = 8 + 8 + 60 + 8;
    let mut donde = vec![];
    let mut s = u(&[textos.len() as u32]);
    let mut p = strg + 4 + 4 * textos.len();
    for x in &textos { donde.push(p as u32); p += 5 + x.len(); }
    s.extend(u(&donde));
    textos.iter().for_each(|x| { s.extend(u(&[x.len() as u32])); s.extend(x.as_bytes()); s.push(0) });
    let nombre = |n: &str| donde[textos.iter().position(|x| x == n).unwrap()] + 4;
    let mut g = vec![0, version, 0, 0];
    g.extend([0; 36]);
    g.extend(u(&[nombre("Prueba"), if version < 17 { 1 } else { 2 }, 3, 1, 0]));
    // CODE: lista, cuerpos y fichas; en las versiones antiguas cada cuerpo sigue a su ficha.
    let code = strg + s.len() + 8;
    let mut c = u(&[codigos.len() as u32]);
    c.extend(vec![0; 4 * codigos.len()]);
    let mut ini = vec![0; codigos.len()];
    for (k, o) in cuerpos.iter().enumerate() {
        if viejo {
            let f = code + c.len();
            c[4 + 4 * k..8 + 4 * k].copy_from_slice(&(f as u32).to_le_bytes());
            c.extend(u(&[nombre(codigos[k].nombre), o.len() as u32]));
        }
        ini[k] = code + c.len();
        c.extend(o);
    }
    if !viejo {
        for (k, o) in cuerpos.iter().enumerate() {
            let f = code + c.len();
            c[4 + 4 * k..8 + 4 * k].copy_from_slice(&(f as u32).to_le_bytes());
            c.extend(u(&[nombre(codigos[k].nombre), o.len() as u32, 0, (ini[k] as i64 - (f as i64 + 12)) as u32, 0]));
        }
    }
    let mut encadena = |v: &[(usize, usize, u32)]| {
        for (i, (k, p, m)) in v.iter().enumerate() {
            let sig = v.get(i + 1).map_or(0, |(k2, p2, _)| ini[*k2] + p2 - ini[*k] - p);
            let q = ini[*k] + p + 4 - code;
            c[q..q + 4].copy_from_slice(&(sig as u32 | m).to_le_bytes());
        }
        (v.len() as u32, (ini[v[0].0] + v[0].1) as u32)
    };
    let mut vari = if viejo { vec![] } else { u(&[0, 0, 0]) };
    for ((n, d), v) in &vars {
        let (veces, i) = encadena(v);
        vari.extend(if viejo { u(&[nombre(n), veces, i]) } else { u(&[nombre(n), *d as u32, 0, veces, i]) });
    }
    let mut func = if viejo { vec![] } else { u(&[funs.len() as u32]) };
    for (n, v) in &funs {
        let (veces, i) = encadena(v);
        func.extend(u(&[nombre(n), veces, if version >= 17 { i + 4 } else { i }]));
    }
    let mut o = vec![];
    for (n, d) in [(b"GEN8", g), (b"STRG", s), (b"CODE", c), (b"VARI", vari), (b"FUNC", func)].into_iter().chain(extra.iter().map(|(n, d)| (*n, d.clone()))) {
        o.extend(n);
        o.extend((d.len() as u32).to_le_bytes());
        o.extend(d);
    }
    [b"FORM".to_vec(), (o.len() as u32).to_le_bytes().to_vec(), o].concat()
}
