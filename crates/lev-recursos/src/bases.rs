//! Otras bases de datos: dBASE se lee entera; las demás, solo se identifican.
use crate::util::*;
use crate::{Clase, Formato, Recurso};

pub fn formato(b: &[u8]) -> Option<Formato> {
    let c = Clase::BaseDeDatos;
    let en = |i: usize, m: &[u8]| tramo(b, i, m.len()).is_ok_and(|x| x == m);
    Some(match b {
        _ if en(4, b"Standard Jet DB\0") => ("Access (Jet)", c, access),
        _ if en(4, b"Standard ACE DB\0") => ("Access (ACE)", c, access),
        _ if en(16, &0xbeef_c0de_u32.to_le_bytes()) => ("LMDB", c, solo),
        _ if en(12, &0x0005_3162u32.to_le_bytes()) => ("Berkeley DB (árbol B)", c, solo),
        _ if en(12, &0x0006_1561u32.to_le_bytes()) => ("Berkeley DB (hash)", c, solo),
        _ if b.len() >= 48 && b.ends_with(&0xdb47_7524_8b80_fb57u64.to_le_bytes()) => ("Tabla de LevelDB", c, solo),
        _ if en(8, b"DUCK") => ("DuckDB", c, |b, r| { r.meta("versión de almacenamiento", le64(b, 12)?); solo(b, r) }),
        _ if b.starts_with(b"REDIS00") => ("Redis RDB", c, |b, r| { r.meta("versión", cadena(tramo(b, 5, 4)?)); solo(b, r) }),
        _ if en(16, b"T-DB") => ("Realm", c, solo),
        _ if b.starts_with(b"!BDN") => ("Outlook PST", c, solo),
        _ if b.starts_with(b"H:2,") || b.starts_with(b"-- H2 0.5/B --") => ("H2", c, solo),
        _ if b.len() > 12 && b.starts_with(b"PAR1") && b.ends_with(b"PAR1") => ("Parquet", c, solo),
        _ if es_dbf(b) => ("dBASE", c, dbf),
        _ => return None,
    })
}
fn solo(_: &[u8], r: &mut Recurso) -> Res<()> {
    r.nota("solo se identifica: su contenido no se lee");
    Ok(())
}
fn access(b: &[u8], r: &mut Recurso) -> Res<()> {
    r.meta("versión", match u8e(b, 20)? { 0 => "Access 97", 1 => "Access 2000-2003", 2 => "Access 2007", 3 => "Access 2010", 4 => "Access 2013", 5 => "Access 2016", 6 => "Access 2019", _ => "desconocida" });
    solo(b, r)
}

fn es_dbf(b: &[u8]) -> bool {
    let (Ok(n), Ok(h), Ok(l)) = (lu(b, 4), le16(b, 8), le16(b, 10)) else { return false };
    let (h, l) = (h as usize, l as usize);
    matches!(b[0], 0x02 | 0x03 | 0x30 | 0x31 | 0x32 | 0x43 | 0x63 | 0x83 | 0x8b | 0x8e | 0xcb | 0xf5)
        && (1..=12).contains(&b[2]) && (1..=31).contains(&b[3])
        && h >= 65 && l >= 2
        && n.checked_mul(l).and_then(|x| x.checked_add(h)).is_some_and(|x| x <= b.len() && b.len() - x <= 4096)
        && (h - 33) % 32 < 8 + 263
        && b.get(32).is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
}
fn dbf(b: &[u8], r: &mut Recurso) -> Res<()> {
    let (n, h, l) = (lu(b, 4)?, le16(b, 8)? as usize, le16(b, 10)? as usize);
    r.meta("fecha", format!("{:04}-{:02}-{:02}", 1900 + b[1] as u32, b[2], b[3]));
    r.meta("filas", n);
    let mut campos = vec![];
    let (mut i, mut p) = (32, 1);
    while u8e(b, i)? != 0x0d && i < h {
        let c = tramo(b, i, 32)?;
        // En los textos largos, los decimales son la parte alta del tamaño.
        let largo = if c[11] == b'C' { le16(c, 16)? as usize } else { c[16] as usize };
        campos.push((String::from_utf8_lossy(&c[..11]).split('\0').next().unwrap_or_default().to_string(), c[11], p, largo));
        p += largo;
        i += 32;
    }
    if p > l {
        return Err("los campos no caben en la fila".into());
    }
    let mut s = campos.iter().map(|c| c.0.clone()).collect::<Vec<_>>().join(",");
    s.push('\n');
    let mut borradas = 0;
    for k in 0..n {
        let f = tramo(b, h + k * l, l)?;
        if f[0] == b'*' {
            borradas += 1;
            continue;
        }
        let v: Vec<String> = campos.iter().map(|(_, t, p, n)| {
            let d = &f[*p..p + n];
            // Sin saber la página de códigos se supone Latin-1, que conserva todos los bytes.
            let x: String = match std::str::from_utf8(d) { Ok(x) => x.into(), Err(_) => d.iter().map(|c| *c as char).collect() };
            let x = x.trim_end_matches(['\0', ' ']);
            let x = match t {
                b'I' if *n == 4 => le32(d, 0).map(|x| (x as i32).to_string()).unwrap_or_default(),
                b'B' if *n == 8 && b[0] >= 0x30 => lef64(d, 0).map(|x| x.to_string()).unwrap_or_default(),
                b'D' if x.trim().len() == 8 && x.is_ascii() => format!("{}-{}-{}", &x[..4], &x[4..6], &x[6..]),
                b'C' => x.to_string(),
                _ => x.trim().to_string(),
            };
            if x.contains([',', '"', '\n']) { format!("\"{}\"", x.replace('"', "\"\"")) } else { x }
        }).collect();
        s += &v.join(",");
        s.push('\n');
    }
    for (c, t, _, n) in &campos {
        r.meta(format!("campo {c}"), format!("{} de {n} bytes", *t as char));
    }
    if campos.iter().any(|c| c.1 == b'M') {
        r.nota("los campos memo están en un archivo aparte");
    }
    if borradas > 0 {
        r.nota(format!("{borradas} filas marcadas como borradas, omitidas"));
    }
    r.abierto("tabla.csv", s);
    Ok(())
}
