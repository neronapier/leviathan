//! Programas que envuelven otros: PyInstaller, .NET de un solo archivo, Electron (asar) y
//! binarios universales de macOS.
use crate::util::*;
use serde_json::Value;
use std::rc::Rc;

fn ejecutable(b: &[u8]) -> bool {
    [&b"MZ"[..], b"\x7fELF", &[0xcf, 0xfa, 0xed, 0xfe], &[0xce, 0xfa, 0xed, 0xfe], &[0xca, 0xfe, 0xba, 0xbe]].iter().any(|m| b.starts_with(m))
}

// ------------------------------------------------------------------ PyInstaller

/// Subconjunto de `marshal` que usa el índice de un PYZ. No crea objetos de código.
enum Dato {
    Entero(i64),
    Texto(String),
    Lista(Vec<Rc<Dato>>),
    Nada,
}
struct Marshal<'a> {
    b: &'a [u8],
    i: usize,
    refs: Vec<Option<Rc<Dato>>>,
}
impl<'a> Marshal<'a> {
    fn bytes(&mut self, n: usize) -> Res<&'a [u8]> {
        let r = tramo(self.b, self.i, n)?;
        self.i += n;
        Ok(r)
    }
    fn u8(&mut self) -> Res<usize> {
        Ok(self.bytes(1)?[0] as usize)
    }
    fn u32(&mut self) -> Res<usize> {
        lu(self.bytes(4)?, 0)
    }
    fn dato(&mut self, nivel: u32) -> Res<Rc<Dato>> {
        let mal = || "índice del PYZ dañado".to_string();
        if nivel > 6 {
            return Err(mal());
        }
        let c = self.u8()? as u8;
        let hueco = (c & 0x80 != 0).then(|| {
            self.refs.push(None);
            self.refs.len() - 1
        });
        let d = match c & 0x7f {
            b'i' => Dato::Entero(self.u32()? as u32 as i32 as i64),
            b'l' => {
                let n = self.u32()? as u32 as i32;
                if n.unsigned_abs() > 4 {
                    return Err(mal());
                }
                let mut v = 0i64;
                for k in 0..n.unsigned_abs() {
                    v += (le16(self.bytes(2)?, 0)? as i64 & 0x7fff) << (15 * k);
                }
                Dato::Entero(if n < 0 { -v } else { v })
            }
            b'u' | b't' | b's' | b'a' | b'A' => {
                let n = self.u32()?;
                Dato::Texto(String::from_utf8_lossy(self.bytes(n)?).into_owned())
            }
            b'z' | b'Z' => {
                let n = self.u8()?;
                Dato::Texto(String::from_utf8_lossy(self.bytes(n)?).into_owned())
            }
            t @ (b'(' | b'[' | b')') => {
                let n = if t == b')' { self.u8()? } else { self.u32()? };
                let mut v = vec![];
                for _ in 0..n {
                    v.push(self.dato(nivel + 1)?);
                }
                Dato::Lista(v)
            }
            // Los diccionarios terminan en '0' y se entregan como lista de pares.
            b'{' => {
                let mut v = vec![];
                while *self.b.get(self.i).ok_or_else(mal)? != b'0' {
                    let k = self.dato(nivel + 1)?;
                    v.push(Rc::new(Dato::Lista(vec![k, self.dato(nivel + 1)?])));
                }
                self.i += 1;
                Dato::Lista(v)
            }
            b'r' => {
                let n = self.u32()?;
                return self.refs.get(n).cloned().flatten().ok_or_else(mal);
            }
            // Los PYZ antiguos marcan los paquetes con un booleano.
            b'T' => Dato::Entero(1),
            b'F' => Dato::Entero(0),
            b'N' => Dato::Nada,
            _ => return Err(mal()),
        };
        let d = Rc::new(d);
        if let Some(h) = hueco {
            self.refs[h] = Some(d.clone());
        }
        Ok(d)
    }
}

/// Cabecera de un .pyc según el número de versión: su tamaño cambió en Python 3.3 y 3.7.
fn cabecera_pyc(magia: &[u8]) -> Vec<u8> {
    let largo = match le16(magia, 0) {
        Ok(3390..=20000) => 16,
        Ok(3190..=3389) => 12,
        _ => 8,
    };
    let mut c = magia.to_vec();
    c.resize(largo, 0);
    c
}

fn abrir_pyz(b: &[u8], s: &mut Salida) -> Res<()> {
    let mal = || "índice del PYZ dañado".to_string();
    let cab = cabecera_pyc(tramo(b, 4, 4)?);
    let toc = Marshal { b: b.get(bu(b, 8)?..).ok_or_else(mal)?, i: 0, refs: vec![] }.dato(0)?;
    let Dato::Lista(toc) = &*toc else { return Err(mal()) };
    let mut malos = vec![];
    for e in toc {
        let Dato::Lista(par) = &**e else { return Err(mal()) };
        let [nombre, datos] = &par[..] else { return Err(mal()) };
        let (Dato::Texto(nombre), Dato::Lista(d)) = (&**nombre, &**datos) else { return Err(mal()) };
        let [t, p, l] = &d[..] else { return Err(mal()) };
        let (Dato::Entero(t), Dato::Entero(p), Dato::Entero(l)) = (&**t, &**p, &**l) else { return Err(mal()) };
        // 0: módulo; 1: paquete; 2: datos; 3: paquete sin código.
        if !(0..=1).contains(t) {
            continue;
        }
        let ruta = format!("PYZ/{}{}.pyc", nombre.replace('.', "/"), if *t == 1 { "/__init__" } else { "" });
        let d = usize::try_from(*p).ok().zip(usize::try_from(*l).ok()).ok_or_else(mal).and_then(|(p, l)| zlib(tramo(b, p, l)?, s.queda()));
        match d {
            Ok(d) => s.poner(&ruta, [&cab[..], &d].concat())?,
            Err(e) if e == TOPE => return Err(e),
            Err(_) => malos.push(nombre.clone()),
        }
    }
    if let Some(p) = malos.first() {
        s.aviso(format!("{} módulos del PYZ dañados o cifrados; el primero: {p}", malos.len()));
    }
    Ok(())
}

struct Parte<'a> {
    tipo: u8,
    nombre: String,
    comprimido: bool,
    datos: &'a [u8],
}
/// Entradas del archivo CArchive pegado al final del ejecutable.
fn partes(b: &[u8]) -> Res<Vec<Parte<'_>>> {
    // Detrás solo puede ir la firma digital.
    let desde = b.len().saturating_sub(1 << 17);
    let c = memchr::memmem::rfind(&b[desde..], b"MEI\x0c\x0b\x0a\x0b\x0e").ok_or("no es un paquete de PyInstaller")? + desde;
    let ini = (c + 88).checked_sub(bu(b, c + 8)?).ok_or("paquete dañado")?;
    let t = tramo(b, ini + bu(b, c + 12)?, bu(b, c + 16)?)?;
    let (mut v, mut i) = (vec![], 0);
    while i + 18 <= t.len() {
        let n = bu(t, i)?;
        let e = tramo(t, i, n)?;
        if n < 18 {
            return Err("índice dañado".into());
        }
        let datos = tramo(b, ini + bu(e, 4)?, bu(e, 8)?)?;
        v.push(Parte { tipo: e[17], nombre: cadena(&e[18..]), comprimido: e[16] == 1, datos });
        i += n;
    }
    Ok(v)
}
pub fn es_pyinstaller(b: &[u8]) -> bool {
    ejecutable(b) && partes(b).is_ok_and(|p| !p.is_empty())
}
/// Guiones y módulos como .pyc completos; lo demás, tal cual.
pub fn abrir_pyinstaller(b: &[u8], s: &mut Salida) -> Res<()> {
    let p = partes(b)?;
    let magia = p.iter().filter(|p| p.tipo == b'z').find_map(|p| {
        // Basta el principio para conocer la versión de Python.
        let mut c = [0; 8];
        if p.comprimido {
            std::io::Read::read_exact(&mut flate2::read::ZlibDecoder::new(p.datos), &mut c).ok()?;
        } else {
            c.copy_from_slice(p.datos.get(..8)?);
        }
        c.starts_with(b"PYZ\0").then(|| cabecera_pyc(&c[4..]))
    });
    if magia.is_none() {
        s.aviso("no se encontró la versión de Python: los guiones salen sin cabecera de .pyc");
    }
    for p in p {
        let d = if p.comprimido { zlib(p.datos, s.queda()) } else { tramo(p.datos, 0, p.datos.len()).map(<[u8]>::to_vec) };
        match (p.tipo, d) {
            // Opciones del arranque y enlaces: no son archivos.
            (b'o' | b'n' | b'd', _) => {}
            (b'z', Ok(d)) if d.starts_with(b"PYZ\0") => {
                s.gastar(d.len())?;
                if let Err(e) = abrir_pyz(&d, s) {
                    if e == TOPE {
                        return Err(e);
                    }
                    s.aviso(format!("{}: {e}", p.nombre));
                }
            }
            (b's' | b'm' | b'M', Ok(d)) => {
                let ya = d.get(2..4) == Some(b"\r\n");
                let cab = magia.as_deref().filter(|_| !ya).unwrap_or_default();
                s.poner(&format!("{}.pyc", p.nombre), [cab, &d].concat())?;
            }
            (_, d) => s.intentar(&p.nombre, d)?,
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ .NET de un solo archivo

const MARCA_NET: [u8; 32] = [
    0x8b, 0x12, 0x02, 0xb9, 0x6a, 0x61, 0x20, 0x38, 0x72, 0x7b, 0x93, 0x02, 0x14, 0xd7, 0xa0, 0x32, 0x13, 0xf5, 0xb9, 0xe6, 0xef, 0xae, 0x33, 0x18,
    0xee, 0x3b, 0x2d, 0xce, 0x24, 0xb3, 0x6a, 0xae,
];
fn cabecera_net(b: &[u8]) -> Option<usize> {
    // Todo lanzador de .NET lleva la marca; la posición solo es distinta de cero si hay contenido.
    let i = memchr::memmem::find(b, &MARCA_NET)?.checked_sub(8)?;
    let p = usize::try_from(le64(b, i).ok()?).ok()?;
    (p > 0 && (1..=20).contains(&le32(b, p).ok()?)).then_some(p)
}
pub fn es_dotnet(b: &[u8]) -> bool {
    ejecutable(b) && cabecera_net(b).is_some()
}
pub fn abrir_dotnet(b: &[u8], s: &mut Salida) -> Res<()> {
    let mut i = cabecera_net(b).ok_or("falta el índice")?;
    let texto = |i: &mut usize| -> Res<String> {
        let (mut n, mut k) = (0usize, 0);
        loop {
            let x = tramo(b, *i, 1)?[0] as usize;
            *i += 1;
            n |= (x & 0x7f) << (7 * k);
            k += 1;
            if x & 0x80 == 0 {
                break;
            }
            if k == 3 {
                return Err("nombre demasiado largo".into());
            }
        }
        let r = String::from_utf8_lossy(tramo(b, *i, n)?).into_owned();
        *i += n;
        Ok(r)
    };
    let (version, n) = (le32(b, i)?, le32(b, i + 8)?);
    i += 12;
    texto(&mut i)?;
    if version >= 2 {
        i += 40;
    }
    for _ in 0..n {
        let (pos, largo) = (us(le64(b, i)?)?, us(le64(b, i + 8)?)?);
        i += 16;
        let mut comp = 0;
        if version >= 6 {
            comp = us(le64(b, i)?)?;
            i += 8;
        }
        i += 1;
        let ruta = texto(&mut i)?;
        let d = if comp == 0 {
            tramo(b, pos, largo).and_then(|d| if d.len() > s.queda() { Err(TOPE.into()) } else { Ok(d.to_vec()) })
        } else if largo > s.queda() {
            return Err(TOPE.into());
        } else {
            tramo(b, pos, comp).and_then(|d| exacto(inflar(d, largo)?, largo))
        };
        s.intentar(&ruta, d)?;
    }
    Ok(())
}

// ------------------------------------------------------------------ Electron (asar)

/// Índice JSON y posición donde empiezan los datos.
fn cabecera_asar(b: &[u8]) -> Res<(&[u8], usize)> {
    let (cab, carga, texto) = (lu(b, 4)?, lu(b, 8)?, lu(b, 12)?);
    if lu(b, 0)? != 4 || suma(carga, 4)? != cab || suma(texto, 4)? > carga {
        return Err("cabecera dañada".into());
    }
    Ok((tramo(b, 16, texto)?, suma(8, cab)?))
}
pub fn es_asar(b: &[u8]) -> bool {
    lu(b, 0) == Ok(4) && cabecera_asar(b).is_ok_and(|(j, _)| j.iter().filter(|c| !c.is_ascii_whitespace()).take(9).eq(b"{\"files\":"))
}
pub fn abrir_asar(b: &[u8], s: &mut Salida) -> Res<()> {
    let (json, base) = cabecera_asar(b)?;
    let raiz: Value = serde_json::from_slice(json).map_err(|e| format!("índice dañado: {e}"))?;
    let (mut pila, mut fuera) = (vec![(String::new(), &raiz)], 0);
    while let Some((dir, nodo)) = pila.pop() {
        let hijos = nodo.get("files").and_then(Value::as_object).ok_or("índice dañado")?;
        for (n, x) in hijos {
            let ruta = format!("{dir}/{n}");
            if x.get("files").is_some() {
                pila.push((ruta, x));
            } else if x.get("link").is_some() {
                s.especiales += 1;
            } else if x.get("unpacked").and_then(Value::as_bool) == Some(true) {
                fuera += 1;
            } else {
                let pos = x.get("offset").and_then(Value::as_str).and_then(|t| t.parse::<usize>().ok());
                let largo = x.get("size").and_then(Value::as_u64).and_then(|t| usize::try_from(t).ok());
                match pos.zip(largo).ok_or_else(|| "entrada sin posición".to_string()).and_then(|(p, l)| tramo(b, suma(base, p)?, l)) {
                    Ok(d) => s.copiar(&ruta, d)?,
                    Err(e) => s.aviso(format!("{}: {e}", sanear(&ruta))),
                }
            }
        }
    }
    if fuera > 0 {
        s.aviso(format!("{fuera} archivos no están aquí, sino en la carpeta app.asar.unpacked"));
    }
    Ok(())
}

// ------------------------------------------------------------------ Mach-O universal

/// (cputype, cpusubtype, posición, tamaño) de cada arquitectura.
fn arquitecturas(b: &[u8]) -> Res<Vec<(u32, u32, usize, usize)>> {
    let ancho = match be32(b, 0)? {
        0xcafe_babe => false,
        0xcafe_babf => true,
        _ => return Err("no es un binario universal".into()),
    };
    // Una clase de Java empieza igual, pero aquí lleva su versión, que es 45 o más.
    let n = bu(b, 4)?;
    if !(1..40).contains(&n) {
        return Err("no es un binario universal".into());
    }
    (0..n)
        .map(|k| {
            let i = 8 + k * if ancho { 32 } else { 20 };
            let (p, l) = if ancho { (us(be64(b, i + 8)?)?, us(be64(b, i + 16)?)?) } else { (bu(b, i + 8)?, bu(b, i + 12)?) };
            Ok((be32(b, i)?, be32(b, i + 4)?, p, l))
        })
        .collect()
}
pub fn es_universal(b: &[u8]) -> bool {
    arquitecturas(b).is_ok_and(|a| a.iter().any(|x| x.2 < b.len()))
}
pub fn abrir_universal(b: &[u8], s: &mut Salida) -> Res<()> {
    for (cpu, sub, p, l) in arquitecturas(b)? {
        let n = match (cpu, sub & 0xff_ffff) {
            (7, _) => "i386".into(),
            (0x0100_0007, 8) => "x86_64h".into(),
            (0x0100_0007, _) => "x86_64".into(),
            (12, _) => format!("arm_{}", sub & 0xff),
            (0x0100_000c, 2) => "arm64e".into(),
            (0x0100_000c, _) => "arm64".into(),
            (18, _) => "ppc".into(),
            (0x0100_0012, _) => "ppc64".into(),
            (c, _) => format!("cpu_{c:x}"),
        };
        match tramo(b, p, l) {
            Ok(d) => s.copiar(&n, d)?,
            Err(e) => s.aviso(format!("{n}: {e}")),
        }
    }
    Ok(())
}
