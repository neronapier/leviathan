//! Lector propio de SQLite 3: esquema y filas, volcados a SQL y a CSV.
use crate::util::*;
use crate::{Clase, Formato, Recurso};
use std::collections::HashSet;
use std::fmt::Write;

pub fn formato(b: &[u8]) -> Option<Formato> {
    b.starts_with(b"SQLite format 3\0").then_some(("SQLite", Clase::BaseDeDatos, abrir))
}

struct Base<'a> {
    b: &'a [u8],
    pagina: usize,
    /// Bytes de cada página que se usan.
    util: usize,
    codif: u32,
}
#[derive(Clone, Debug, PartialEq)]
enum Valor<'a> {
    Nulo,
    Entero(i64),
    Real(f64),
    Texto(std::borrow::Cow<'a, [u8]>),
    Blob(std::borrow::Cow<'a, [u8]>),
}
use Valor::*;

/// Entero variable de SQLite: hasta nueve bytes.
fn varint(b: &[u8], i: &mut usize) -> Res<u64> {
    let mut v = 0u64;
    for k in 0..9 {
        let c = u8e(b, *i)?;
        *i += 1;
        if k == 8 {
            return Ok(v << 8 | c as u64);
        }
        v = v << 7 | (c & 127) as u64;
        if c < 128 {
            break;
        }
    }
    Ok(v)
}

impl<'a> Base<'a> {
    fn pag(&self, n: usize) -> Res<&'a [u8]> {
        tramo(self.b, n.checked_sub(1).ok_or("página 0")?.saturating_mul(self.pagina), self.pagina)
    }
    /// Carga de una celda, siguiendo sus páginas de desborde.
    fn carga(&self, p: &'a [u8], i: usize, largo: usize, hoja_tabla: bool) -> Res<std::borrow::Cow<'a, [u8]>> {
        let u = self.util;
        let max = if hoja_tabla { u - 35 } else { (u - 12) * 64 / 255 - 23 };
        if largo <= max {
            return Ok(tramo(p, i, largo)?.into());
        }
        if largo > self.b.len() {
            return Err("carga mayor que el archivo".into());
        }
        let min = (u - 12) * 32 / 255 - 23;
        let k = min + (largo - min) % (u - 4);
        let local = if k <= max { k } else { min };
        let mut v = tramo(p, i, local)?.to_vec();
        let mut sig = bu(p, i + local)?;
        while v.len() < largo {
            let q = self.pag(sig)?;
            sig = bu(q, 0)?;
            v.extend(tramo(q, 4, (u - 4).min(largo - v.len()))?);
        }
        Ok(v.into())
    }
    /// Recorre un árbol en orden y entrega (rowid, registro). En los índices, el rowid es 0.
    fn recorrer(&self, raiz: usize, notas: &mut Vec<String>, f: &mut dyn FnMut(i64, std::borrow::Cow<'a, [u8]>) -> Res<()>) -> Res<()> {
        enum Paso<'a> {
            Pagina(usize),
            Celda(std::borrow::Cow<'a, [u8]>),
        }
        let mut vistas = HashSet::new();
        let mut pila = vec![Paso::Pagina(raiz)];
        while let Some(x) = pila.pop() {
            let n = match x {
                Paso::Celda(c) => {
                    f(0, c)?;
                    continue;
                }
                Paso::Pagina(n) => n,
            };
            if !vistas.insert(n) {
                notas.push(format!("página {n} repetida en un ciclo"));
                continue;
            }
            let p = match self.pag(n) {
                Ok(p) => p,
                Err(e) => {
                    notas.push(format!("página {n}: {e}"));
                    continue;
                }
            };
            let h = if n == 1 { 100 } else { 0 };
            let (tipo, celdas) = (p[h], be16(p, h + 3)? as usize);
            let cab = if matches!(tipo, 2 | 5) { 12 } else { 8 };
            let pos = |k: usize| be16(p, h + cab + k * 2).map(|x| x as usize);
            let mut hijas = vec![];
            for k in 0..celdas {
                let r = (|| -> Res<()> {
                    let mut i = pos(k)?;
                    match tipo {
                        5 => hijas.push(Paso::Pagina(bu(p, i)?)),
                        13 => {
                            let l = us(varint(p, &mut i)?)?;
                            let id = varint(p, &mut i)? as i64;
                            f(id, self.carga(p, i, l, true)?)?;
                        }
                        2 | 10 => {
                            if tipo == 2 {
                                hijas.push(Paso::Pagina(bu(p, i)?));
                                i += 4;
                            }
                            let l = us(varint(p, &mut i)?)?;
                            let c = self.carga(p, i, l, false)?;
                            if tipo == 2 { hijas.push(Paso::Celda(c)) } else { f(0, c)? }
                        }
                        _ => {}
                    }
                    Ok(())
                })();
                if let Err(e) = r {
                    if e == LLENO {
                        return Err(e);
                    }
                    notas.push(format!("página {n}, celda {k}: {e}"));
                }
            }
            match tipo {
                2 | 5 => hijas.push(Paso::Pagina(bu(p, h + 8)?)),
                10 | 13 => {}
                t => notas.push(format!("página {n} de tipo {t} desconocido")),
            }
            pila.extend(hijas.into_iter().rev());
        }
        Ok(())
    }
    fn texto(&self, b: &[u8]) -> Option<String> {
        match self.codif {
            2 | 3 => {
                let v: Vec<u16> = b.as_chunks::<2>().0.iter().map(|c| if self.codif == 2 { u16::from_le_bytes([c[0], c[1]]) } else { u16::from_be_bytes([c[0], c[1]]) }).collect();
                String::from_utf16(&v).ok().filter(|_| b.len().is_multiple_of(2))
            }
            _ => String::from_utf8(b.to_vec()).ok(),
        }
    }
}
const LLENO: &str = "el volcado supera el tamaño máximo";

fn registro(b: &[u8]) -> Res<Vec<Valor<'_>>> {
    let mut i = 0;
    let fin = us(varint(b, &mut i)?)?;
    let mut d = fin;
    let mut v = vec![];
    while i < fin {
        let t = varint(b, &mut i)?;
        let ent = |n: usize| -> Res<Valor> {
            let c = tramo(b, d, n)?;
            // Con signo, del byte alto al bajo.
            Ok(Entero(c.iter().skip(1).fold(c[0] as i8 as i64, |a, x| a << 8 | *x as i64)))
        };
        let (x, n) = match t {
            0 => (Nulo, 0),
            1..=4 => (ent(t as usize)?, t as usize),
            5 => (ent(6)?, 6),
            6 => (ent(8)?, 8),
            7 => (Real(bef64(b, d)?), 8),
            8 | 9 => (Entero(t as i64 - 8), 0),
            10 | 11 => return Err("tipo de valor reservado".into()),
            _ => {
                let n = us((t - 12) / 2)?;
                let c = tramo(b, d, n)?.into();
                (if t % 2 == 0 { Blob(c) } else { Texto(c) }, n)
            }
        };
        d += n;
        v.push(x);
    }
    Ok(v)
}

// ------------------------------------------------------------------ CREATE TABLE

#[derive(Debug, Default, Clone)]
struct Columna {
    nombre: String,
    /// Afinidad real: SQLite guarda como enteros los reales sin decimales.
    real: bool,
    /// Alias del rowid.
    alias: bool,
    /// Se calcula al leer: no está guardada.
    virtual_: bool,
    generada: bool,
    defecto: Option<String>,
}
#[derive(Debug, Default)]
struct Tabla {
    columnas: Vec<Columna>,
    clave: Vec<String>,
    sin_rowid: bool,
}

/// Palabras, nombres entre comillas (con el primer carácter `"`), literales (`'`) y signos.
fn trocear(s: &str) -> Vec<String> {
    let c: Vec<char> = s.chars().collect();
    let (mut v, mut i) = (vec![], 0);
    while i < c.len() {
        let x = c[i];
        if x.is_whitespace() {
            i += 1;
        } else if x == '-' && c.get(i + 1) == Some(&'-') {
            while i < c.len() && c[i] != '\n' {
                i += 1;
            }
        } else if x == '/' && c.get(i + 1) == Some(&'*') {
            i += 2;
            while i < c.len() && !(c[i] == '*' && c.get(i + 1) == Some(&'/')) {
                i += 1;
            }
            i += 2;
        } else if matches!(x, '"' | '`' | '[' | '\'') {
            let f = if x == '[' { ']' } else { x };
            let mut t = String::from(if x == '\'' { '\'' } else { '"' });
            i += 1;
            while i < c.len() {
                if c[i] == f {
                    if f != ']' && c.get(i + 1) == Some(&f) {
                        i += 1;
                    } else {
                        break;
                    }
                }
                t.push(c[i]);
                i += 1;
            }
            i += 1;
            v.push(t);
        } else if x.is_alphanumeric() || x == '_' || x == '$' || x == '.' || !x.is_ascii() {
            let ini = i;
            while i < c.len() && (c[i].is_alphanumeric() || matches!(c[i], '_' | '$' | '.') || !c[i].is_ascii()) {
                i += 1;
            }
            v.push(c[ini..i].iter().collect());
        } else {
            v.push(x.to_string());
            i += 1;
        }
    }
    v
}
fn limpio(t: &str) -> String {
    t.strip_prefix(['"', '\'']).unwrap_or(t).to_string()
}
fn literal(t: &str) -> String {
    match t.strip_prefix('\'') {
        Some(x) => format!("'{}'", x.replace('\'', "''")),
        None => t.strip_prefix('"').map_or(t.into(), |x| format!("'{}'", x.replace('\'', "''"))),
    }
}
fn analizar(sql: &str) -> Option<Tabla> {
    let t = trocear(sql);
    let ini = t.iter().position(|x| x == "(")?;
    let mut partes: Vec<Vec<&str>> = vec![vec![]];
    let (mut n, mut fin) = (0, t.len());
    for (k, x) in t.iter().enumerate().skip(ini) {
        match x.as_str() {
            "(" => n += 1,
            ")" => n -= 1,
            _ => {}
        }
        if n == 0 {
            fin = k;
            break;
        }
        if n == 1 && x == "," {
            partes.push(vec![]);
        } else if k > ini {
            partes.last_mut()?.push(x);
        }
    }
    let cola: String = t.get(fin + 1..)?.join(" ").to_uppercase();
    let mut r = Tabla { sin_rowid: cola.contains("WITHOUT ROWID"), ..Default::default() };
    for p in partes {
        let may: Vec<String> = p.iter().map(|x| x.to_uppercase()).collect();
        let m = |k: usize| may.get(k).map_or("", |x| x.as_str());
        if matches!(m(0), "PRIMARY" | "UNIQUE" | "CHECK" | "FOREIGN" | "CONSTRAINT") {
            if let Some(k) = may.iter().position(|x| x == "PRIMARY") {
                // Solo los nombres: se saltan COLLATE, ASC y DESC.
                let mut espera = true;
                for x in &p[(k + 3).min(p.len())..] {
                    match *x {
                        ")" => break,
                        "," => espera = true,
                        x if espera => {
                            r.clave.push(limpio(x));
                            espera = false;
                        }
                        _ => {}
                    }
                }
            }
            continue;
        }
        let mut c = Columna { nombre: limpio(p.first()?), ..Default::default() };
        let corte = (1..p.len()).find(|k| matches!(m(*k), "PRIMARY" | "NOT" | "NULL" | "UNIQUE" | "CHECK" | "DEFAULT" | "COLLATE" | "REFERENCES" | "GENERATED" | "AS" | "CONSTRAINT")).unwrap_or(p.len());
        let tipo = may[1..corte.max(1)].join(" ").replace('"', "");
        let entera = tipo.contains("INT");
        c.real = !entera && !["CHAR", "CLOB", "TEXT", "BLOB"].iter().any(|x| tipo.contains(x)) && ["REAL", "FLOA", "DOUB"].iter().any(|x| tipo.contains(x));
        if let Some(k) = may.iter().position(|x| x == "PRIMARY").filter(|k| *k >= corte) {
            // Con DESC en la propia columna, por un error histórico, no es un alias.
            c.alias = tipo == "INTEGER" && m(k + 2) != "DESC";
            r.clave.push(c.nombre.clone());
        }
        if let Some(k) = may.iter().position(|x| x == "AS").filter(|k| *k >= corte && m(k + 1) == "(") {
            c.generada = true;
            c.virtual_ = !may[k..].iter().any(|x| x == "STORED");
        }
        if let Some(k) = may.iter().position(|x| x == "DEFAULT").filter(|k| *k >= corte) {
            c.defecto = Some(match m(k + 1) {
                "(" => {
                    let mut n = 0;
                    let mut s = vec![];
                    for x in &p[k + 1..] {
                        n += (*x == "(") as i32 - (*x == ")") as i32;
                        s.push(literal(x));
                        if n == 0 {
                            break;
                        }
                    }
                    s.join(" ")
                }
                "-" | "+" => format!("{}{}", m(k + 1), p.get(k + 2)?),
                _ => literal(p.get(k + 1)?),
            });
        }
        r.columnas.push(c);
    }
    if r.clave.len() == 1 && !r.sin_rowid {
        // PRIMARY KEY(x) aparte también crea un alias si la columna es INTEGER.
        let sola = r.clave[0].clone();
        let entera = trocear(sql).windows(2).any(|w| limpio(&w[0]).eq_ignore_ascii_case(&sola) && w[1].eq_ignore_ascii_case("INTEGER"));
        let aparte = !r.columnas.iter().any(|c| c.alias);
        if aparte && entera && sql.to_uppercase().split_whitespace().collect::<String>().contains("PRIMARYKEY(")  {
            r.columnas.iter_mut().filter(|c| c.nombre.eq_ignore_ascii_case(&sola)).for_each(|c| c.alias = true);
        }
    }
    if r.sin_rowid {
        r.columnas.iter_mut().for_each(|c| c.alias = false);
    }
    Some(r)
}
impl Tabla {
    /// Posición en el registro de cada columna guardada; `None` si no se guarda.
    fn posiciones(&self) -> Vec<Option<usize>> {
        let mut orden: Vec<usize> = vec![];
        if self.sin_rowid {
            for k in &self.clave {
                if let Some(i) = self.columnas.iter().position(|c| c.nombre.eq_ignore_ascii_case(k)).filter(|i| !orden.contains(i)) {
                    orden.push(i);
                }
            }
        }
        for (i, c) in self.columnas.iter().enumerate() {
            if !c.virtual_ && !orden.contains(&i) {
                orden.push(i);
            }
        }
        (0..self.columnas.len()).map(|i| orden.iter().position(|x| *x == i)).collect()
    }
}

// ------------------------------------------------------------------ Volcado

fn identificador(t: &str) -> String {
    format!("\"{}\"", t.replace('"', "\"\""))
}
fn hex(b: &[u8]) -> String {
    b.iter().fold(String::with_capacity(b.len() * 2), |mut s, x| {
        _ = write!(s, "{x:02X}");
        s
    })
}
impl Base<'_> {
    fn sql(&self, v: &Valor) -> String {
        match v {
            Nulo => "NULL".into(),
            Entero(i64::MIN) => "(-9223372036854775807-1)".into(),
            Entero(x) => x.to_string(),
            Real(x) if x.is_infinite() => if *x > 0.0 { "9e999" } else { "-9e999" }.into(),
            Real(x) => format!("{x:?}"),
            Texto(t) => match self.texto(t) {
                Some(t) if !t.contains('\0') => format!("'{}'", t.replace('\'', "''")),
                _ => format!("CAST(X'{}' AS TEXT)", hex(t)),
            },
            Blob(b) => format!("X'{}'", hex(b)),
        }
    }
    fn csv(&self, v: &Valor) -> String {
        let t = match v {
            Nulo => return String::new(),
            Entero(x) => return x.to_string(),
            Real(x) => return format!("{x:?}"),
            Texto(t) => self.texto(t).unwrap_or_else(|| String::from_utf8_lossy(t).into_owned()),
            Blob(b) => return format!("0x{}", hex(b)),
        };
        // Vacío y nulo se distinguen por las comillas.
        if t.is_empty() || t.contains([',', '"', '\n', '\r']) { format!("\"{}\"", t.replace('"', "\"\"")) } else { t }
    }
}

fn abrir(b: &[u8], r: &mut Recurso) -> Res<()> {
    let pagina = match be16(b, 16)? { 1 => 65536, n => n as usize };
    if !pagina.is_power_of_two() || pagina < 512 {
        return Err("tamaño de página imposible".into());
    }
    let util = pagina.checked_sub(u8e(b, 20)? as usize).filter(|u| *u >= 480).ok_or("espacio reservado imposible")?;
    let d = Base { b, pagina, util, codif: be32(b, 56)? };
    r.meta("tamaño de página", pagina);
    r.meta("páginas", b.len() / pagina);
    r.meta("páginas libres", be32(b, 36)?);
    r.meta("codificación", ["UTF-8", "UTF-8", "UTF-16LE", "UTF-16BE"].get(d.codif as usize).copied().unwrap_or("desconocida"));
    r.meta("versión del usuario", be32(b, 60)?);
    r.meta("identificador de aplicación", format!("0x{:08x}", be32(b, 68)?));
    let v = be32(b, 96)?;
    r.meta("escrita con SQLite", format!("{}.{}.{}", v / 1_000_000, v / 1000 % 1000, v % 1000));
    if b[18] == 2 {
        r.nota("usa un registro WAL: los últimos cambios pueden estar en el archivo «-wal»");
    }
    let mut notas = vec![];
    // Esquema: tipo, nombre, tabla, raíz y SQL.
    let mut esq: Vec<(String, String, String, usize, Option<String>)> = vec![];
    d.recorrer(1, &mut notas, &mut |_, c| {
        let v = registro(&c)?;
        let t = |k: usize| match v.get(k) { Some(Texto(t)) => d.texto(t), _ => None };
        let raiz = match v.get(3) { Some(Entero(x)) => usize::try_from(*x).unwrap_or(0), _ => 0 };
        esq.push((t(0).ok_or("esquema dañado")?, t(1).ok_or("esquema dañado")?, t(2).unwrap_or_default(), raiz, t(4)));
        Ok(())
    })?;
    let mut sql = String::new();
    if d.codif > 1 {
        _ = writeln!(sql, "PRAGMA encoding='{}';", if d.codif == 2 { "UTF-16le" } else { "UTF-16be" });
    }
    sql.push_str("PRAGMA foreign_keys=OFF;\nBEGIN TRANSACTION;\n");
    let mut usados = HashSet::new();
    let (mut csvs, mut virtuales) = (vec![], false);
    for (_, nombre, _, raiz, ddl) in esq.iter().filter(|e| e.0 == "table") {
        let ddl = ddl.as_deref().unwrap_or_default();
        if *raiz == 0 {
            // Tabla virtual: su contenido está en otras tablas, que sí se vuelcan.
            if !virtuales {
                sql.push_str("PRAGMA writable_schema=ON;\n");
                virtuales = true;
            }
            let n = nombre.replace('\'', "''");
            _ = writeln!(sql, "INSERT INTO sqlite_schema(type,name,tbl_name,rootpage,sql) VALUES('table','{n}','{n}',0,'{}');", ddl.replace('\'', "''"));
            r.meta("tabla virtual", nombre);
            continue;
        }
        let interna = nombre.starts_with("sqlite_");
        let Some(t) = analizar(ddl).filter(|t| !t.columnas.is_empty()) else {
            r.nota(format!("tabla {nombre}: no se entiende su definición"));
            continue;
        };
        if nombre == "sqlite_sequence" {
            sql.push_str("DELETE FROM sqlite_sequence;\n");
        } else if nombre.starts_with("sqlite_stat") {
            sql.push_str("ANALYZE sqlite_schema;\n");
        } else {
            _ = writeln!(sql, "{ddl};");
        }
        let pos = t.posiciones();
        let visibles: Vec<usize> = (0..t.columnas.len()).filter(|k| !t.columnas[*k].generada).collect();
        let cols = if visibles.len() < t.columnas.len() { format!("({})", visibles.iter().map(|k| identificador(&t.columnas[*k].nombre)).collect::<Vec<_>>().join(",")) } else { String::new() };
        let mut csv = visibles.iter().map(|k| d.csv(&Texto(t.columnas[*k].nombre.as_bytes().into()))).collect::<Vec<_>>().join(",");
        if d.codif > 1 {
            csv = visibles.iter().map(|k| t.columnas[*k].nombre.clone()).collect::<Vec<_>>().join(",");
        }
        csv.push('\n');
        let (mut filas, mut n) = (String::new(), 0usize);
        let resultado = d.recorrer(*raiz, &mut notas, &mut |id, c| {
            let v = registro(&c)?;
            let (mut fs, mut fc) = (vec![], vec![]);
            for k in &visibles {
                let col = &t.columnas[*k];
                match pos[*k].and_then(|p| v.get(p)) {
                    Some(Nulo) if col.alias => (fs.push(id.to_string()), fc.push(id.to_string())),
                    Some(Entero(x)) if col.real => { let x = Real(*x as f64); (fs.push(d.sql(&x)), fc.push(d.csv(&x))) }
                    Some(x) => (fs.push(d.sql(x)), fc.push(d.csv(x))),
                    // Columna añadida después de escribir la fila: vale lo que diga la tabla.
                    None => { let x = col.defecto.clone().unwrap_or("NULL".into()); fc.push(if x == "NULL" { String::new() } else { x.clone() }); (fs.push(x), ()) }
                };
            }
            _ = writeln!(filas, "INSERT INTO {}{cols} VALUES({});", identificador(nombre), fs.join(","));
            _ = writeln!(csv, "{}", fc.join(","));
            n += 1;
            if filas.len() + sql.len() > TOPE / 2 { Err(LLENO.into()) } else { Ok(()) }
        });
        sql.push_str(&filas);
        r.meta(format!("tabla {nombre}"), format!("{n} filas, {} columnas", t.columnas.len()));
        resultado.map_err(|e| format!("tabla {nombre}: {e}"))?;
        if !interna {
            let mut ruta = format!("tablas/{}.csv", nombre_seguro(nombre));
            while !usados.insert(ruta.to_lowercase()) {
                ruta.insert(ruta.len() - 4, '_');
            }
            csvs.push((ruta, csv));
        }
    }
    for (tipo, nombre, _, _, ddl) in esq.iter().filter(|e| e.0 != "table") {
        r.meta(match tipo.as_str() { "index" => "índice", "view" => "vista", "trigger" => "disparador", x => x }, nombre);
        if let Some(x) = ddl {
            _ = writeln!(sql, "{x};");
        }
    }
    if virtuales {
        sql.push_str("PRAGMA writable_schema=OFF;\n");
    }
    sql.push_str("COMMIT;\n");
    r.abierto("volcado.sql", sql);
    csvs.into_iter().for_each(|(p, c)| r.abierto(p, c));
    notas.into_iter().for_each(|n| r.nota(n));
    Ok(())
}
