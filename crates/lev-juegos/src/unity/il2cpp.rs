//! IL2CPP: une `global-metadata.dat` (nombres, tipos y métodos) con el ejecutable nativo (direcciones y tabla de tipos).
//! Versiones comprobadas con juegos reales: 29, 31 y 112. Las demás se rechazan: su orden de campos es otro.
use super::binario::Binario;
use crate::util::*;
use rayon::prelude::*;
use std::collections::HashMap;
use std::fmt::Write;

const MARCA: u32 = 0xfab1_1baf;

#[derive(Clone, Copy, Debug, Default)]
struct Parte {
    pos: usize,
    largo: usize,
    cuenta: usize,
}
impl Parte {
    fn paso(self) -> usize {
        self.largo.checked_div(self.cuenta).unwrap_or(0)
    }
}
pub struct Imagen {
    pub nombre: String,
    pub tipos: std::ops::Range<usize>,
    /// Índice del primer método; en las versiones con ficha por método no hace falta.
    metodo: Option<usize>,
}
#[derive(Debug, Default)]
pub struct Tipo {
    pub nombre: String,
    pub espacio: String,
    declarante: i32,
    padre: i32,
    generico: i32,
    pub marcas: u32,
    pub campos: std::ops::Range<usize>,
    pub metodos: std::ops::Range<usize>,
    interfaces: std::ops::Range<usize>,
    enumerado: bool,
    por_valor: bool,
}
pub struct Campo {
    pub nombre: String,
    pub tipo: i32,
}
pub struct Metodo {
    pub nombre: String,
    pub retorno: i32,
    pub params: Vec<(String, i32)>,
    generico: i32,
    pub marcas: u16,
    /// Posición en la tabla de direcciones de su imagen.
    fila: usize,
}
/// Metadatos solos, sin el ejecutable.
pub struct Metadatos {
    pub version: u32,
    b: Vec<u8>,
    textos: Parte,
    metodos: Parte,
    params: Parte,
    campos: Parte,
    tipos: Parte,
    imagenes: Parte,
    contenedores: Parte,
    genericos: Parte,
    interfaces: Parte,
    literales: Parte,
    literales_datos: Parte,
    firmas: Parte,
    /// Anchos de los índices de la versión 112: tipo, definición, contenedor, campo, método, parámetro y los demás de la definición.
    w: Anchos,
}
#[derive(Clone, Copy, Debug, Default)]
struct Anchos {
    tipo: usize,
    def: usize,
    cont: usize,
    campo: usize,
    metodo: usize,
    param: usize,
    generico: usize,
    firma: usize,
    evento: usize,
    prop: usize,
    anidado: usize,
    interfaz: usize,
    vtabla: usize,
    ifo: usize,
    exportado: usize,
}
/// Índice de 1, 2 o 4 bytes; todos los bits a uno significan «ninguno».
fn indice(l: &mut Lector, ancho: usize) -> Res<i32> {
    Ok(match ancho {
        1 => match l.u8()? { 0xff => -1, x => x as i32 },
        2 => match l.u16()? { 0xffff => -1, x => x as i32 },
        _ => l.i32()?,
    })
}
fn rango(inicio: i32, n: u16) -> std::ops::Range<usize> {
    let i = usize::try_from(inicio).unwrap_or(0);
    i..i + if inicio < 0 { 0 } else { n as usize }
}
fn ancho(n: usize) -> usize {
    if n <= 0xff { 1 } else if n <= 0xffff { 2 } else { 4 }
}

pub fn es(b: &[u8]) -> bool {
    le32(b, 0) == Ok(MARCA)
}
impl Metadatos {
    pub fn abrir(b: Vec<u8>) -> Res<Self> {
        if !es(&b) {
            return Err("global-metadata.dat no tiene su marca: está cifrado o modificado, y no se intenta descifrar".into());
        }
        let version = le32(&b, 4)?;
        let nueva = version >= 100;
        if !matches!(version, 29 | 31 | 112) {
            return Err(format!("versión {version} de los metadatos de IL2CPP sin soporte (sí 29, 31 y 112)"));
        }
        let paso = if nueva { 12 } else { 8 };
        let p = |k: usize, fijo: usize| -> Res<Parte> {
            let i = 8 + k * paso;
            let (pos, largo) = (le32(&b, i)? as usize, le32(&b, i + 4)? as usize);
            tramo(&b, pos, largo).map_err(|_| "tabla de metadatos fuera del archivo")?;
            let cuenta = if nueva { le32(&b, i + 8)? as usize } else { largo.checked_div(fijo).unwrap_or(0) };
            if !largo.is_multiple_of(if nueva { 1 } else { fijo.max(1) }) || cuenta > largo {
                return Err("los tamaños de las tablas de metadatos no cuadran".into());
            }
            Ok(Parte { pos, largo, cuenta })
        };
        let mut m = if nueva {
            let mut w = Anchos { cont: ancho(p(15, 0)?.cuenta), campo: ancho(p(12, 0)?.cuenta), metodo: ancho(p(6, 0)?.cuenta), param: ancho(p(11, 0)?.cuenta), generico: ancho(p(13, 0)?.cuenta), firma: ancho(p(5, 0)?.largo), evento: ancho(p(3, 0)?.cuenta), prop: ancho(p(4, 0)?.cuenta), anidado: ancho(p(16, 0)?.cuenta), interfaz: ancho(p(17, 0)?.cuenta), vtabla: ancho(p(18, 0)?.cuenta), ifo: ancho(p(19, 0)?.cuenta), def: ancho(p(20, 0)?.cuenta), exportado: ancho(p(33, 0)?.cuenta), tipo: 0 };
            w.tipo = p(12, 0)?.paso().saturating_sub(4);
            Metadatos { version, literales: p(0, 0)?, literales_datos: p(1, 0)?, textos: p(2, 0)?, firmas: p(5, 0)?, metodos: p(6, 0)?, params: p(11, 0)?, campos: p(12, 0)?, genericos: p(13, 0)?, contenedores: p(15, 0)?, interfaces: p(17, 0)?, tipos: p(20, 0)?, imagenes: p(23, 0)?, w, b: vec![] }
        } else {
            Metadatos { version, literales: p(0, 8)?, literales_datos: p(1, 1)?, textos: p(2, 1)?, firmas: Parte::default(), metodos: p(5, if version == 31 { 36 } else { 32 })?, params: p(10, 12)?, campos: p(11, 12)?, genericos: p(12, 16)?, contenedores: p(14, 16)?, interfaces: p(16, 4)?, tipos: p(19, 88)?, imagenes: p(20, 40)?, w: Anchos { tipo: 4, ..Default::default() }, b: vec![] }
        };
        m.b = b;
        if nueva {
            // El tamaño de cada registro es la suma de sus campos: si no cuadra, el formato es otro.
            let w = m.w;
            let def = 8 + w.tipo * 3 + w.cont + 4 + w.campo + w.metodo + w.evento + w.prop + w.anidado + w.interfaz + w.vtabla + w.ifo + 20;
            let met = 4 + w.def + w.param + w.cont + 6 + w.firma;
            let cuadra = |p: Parte, n: usize| p.cuenta == 0 || p.largo == p.cuenta * n;
            if ![2, 4].contains(&w.tipo) || !cuadra(m.tipos, def) || !cuadra(m.metodos, met) || !cuadra(m.campos, 4 + w.tipo) || !cuadra(m.params, 4) || !cuadra(m.interfaces, w.tipo) || !cuadra(m.contenedores, 7 + w.generico) {
                return Err(format!("los registros de la versión {version} no tienen el tamaño esperado"));
            }
        }
        Ok(m)
    }
    fn lector(&self, p: Parte, k: usize) -> Res<Lector<'_>> {
        if k >= p.cuenta {
            return Err("índice fuera de su tabla".into());
        }
        Ok(Lector::nuevo(tramo(&self.b, p.pos + k * p.paso(), p.paso())?, false))
    }
    fn texto(&self, i: u32) -> Res<String> {
        let t = tramo(&self.b, self.textos.pos, self.textos.largo)?;
        Lector { b: t, i: i as usize, grande: false }.cadena0()
    }
    pub fn n_tipos(&self) -> usize {
        self.tipos.cuenta
    }
    pub fn imagenes(&self) -> Res<Vec<Imagen>> {
        (0..self.imagenes.cuenta).map(|k| {
            let mut l = self.lector(self.imagenes, k)?;
            let nombre = self.texto(l.u32()?)?;
            l.i32()?;
            let nueva = self.version >= 100;
            let i = us(indice(&mut l, if nueva { self.w.def } else { 4 })?.max(0))?;
            let n = l.u32()? as usize;
            if i + n > self.tipos.cuenta {
                return Err("imagen con tipos que no existen".into());
            }
            let mut metodo = None;
            if nueva {
                indice(&mut l, self.w.exportado)?;
                l.bytes(20)?;
                metodo = Some(us(indice(&mut l, self.w.metodo)?)?);
            }
            Ok(Imagen { nombre, tipos: i..i + n, metodo })
        }).collect()
    }
    pub fn tipo(&self, k: usize) -> Res<Tipo> {
        let mut l = self.lector(self.tipos, k)?;
        let mut t = Tipo { nombre: self.texto(l.u32()?)?, espacio: self.texto(l.u32()?)?, ..Default::default() };
        let nueva = self.version >= 100;
        let w = if nueva { self.w } else { Anchos { tipo: 4, def: 4, cont: 4, campo: 4, metodo: 4, param: 4, generico: 4, firma: 4, evento: 4, prop: 4, anidado: 4, interfaz: 4, vtabla: 4, ifo: 4, exportado: 4 } };
        indice(&mut l, w.tipo)?;
        t.declarante = indice(&mut l, w.tipo)?;
        t.padre = indice(&mut l, w.tipo)?;
        if !nueva {
            l.i32()?;
        }
        t.generico = indice(&mut l, w.cont)?;
        t.marcas = l.u32()?;
        let (c, m) = (indice(&mut l, w.campo)?, indice(&mut l, w.metodo)?);
        indice(&mut l, w.evento)?;
        indice(&mut l, w.prop)?;
        indice(&mut l, w.anidado)?;
        let itf = indice(&mut l, w.interfaz)?;
        indice(&mut l, w.vtabla)?;
        indice(&mut l, w.ifo)?;
        t.metodos = rango(m, l.u16()?);
        l.u16()?;
        t.campos = rango(c, l.u16()?);
        l.bytes(6)?;
        t.interfaces = rango(itf, l.u16()?);
        l.u16()?;
        let bits = l.u32()?;
        (t.por_valor, t.enumerado) = (bits & 1 != 0, bits & 2 != 0);
        Ok(t)
    }
    pub fn campo(&self, k: usize) -> Res<Campo> {
        let mut l = self.lector(self.campos, k)?;
        Ok(Campo { nombre: self.texto(l.u32()?)?, tipo: indice(&mut l, self.w.tipo)? })
    }
    fn param(&self, k: usize) -> Res<(String, i32)> {
        let mut l = self.lector(self.params, k)?;
        let n = self.texto(l.u32()?)?;
        if self.version >= 100 {
            return Ok((n, -1));
        }
        l.u32()?;
        Ok((n, l.i32()?))
    }
    /// `imagen` da el origen de la numeración en la versión 112.
    pub fn metodo(&self, k: usize, imagen: &Imagen) -> Res<Metodo> {
        let mut l = self.lector(self.metodos, k)?;
        let nombre = self.texto(l.u32()?)?;
        if self.version < 100 {
            l.i32()?;
            let retorno = l.i32()?;
            if self.version == 31 {
                l.u32()?;
            }
            let (p, generico, ficha, marcas) = (l.i32()?, l.i32()?, l.u32()?, l.u16()?);
            l.u32()?;
            let params = rango(p, l.u16()?).map(|k| self.param(k)).collect::<Res<_>>()?;
            return Ok(Metodo { nombre, retorno, params, generico, marcas, fila: (ficha as usize & 0xff_ffff).wrapping_sub(1) });
        }
        indice(&mut l, self.w.def)?;
        let (p, generico, marcas) = (indice(&mut l, self.w.param)?, indice(&mut l, self.w.cont)?, l.u16()?);
        l.u32()?;
        // La firma: tipo devuelto, número de parámetros y sus tipos.
        let mut f = Lector { b: tramo(&self.b, self.firmas.pos, self.firmas.largo)?, i: us(indice(&mut l, self.w.firma)?)?, grande: false };
        let retorno = indice(&mut f, self.w.tipo)?;
        let n = f.u8()?;
        if n >= 0x80 {
            return Err("firma con demasiados parámetros".into());
        }
        let params = rango(if n == 0 { 0 } else { p }, n as u16).map(|k| Ok((self.param(k)?.0, indice(&mut f, self.w.tipo)?))).collect::<Res<_>>()?;
        Ok(Metodo { nombre, retorno, params, generico, marcas, fila: k.wrapping_sub(imagen.metodo.unwrap_or(0)) })
    }
    /// Nombres de los parámetros genéricos de un contenedor.
    fn genericos(&self, k: i32) -> Vec<String> {
        let f = || -> Res<Vec<String>> {
            let mut l = self.lector(self.contenedores, us(k)?)?;
            l.i32()?;
            let (n, i) = if self.version >= 100 {
                let n = l.u16()?;
                l.u8()?;
                (n, indice(&mut l, self.w.generico)?)
            } else {
                let n = l.i32()?.clamp(0, 1000) as u16;
                l.i32()?;
                (n, l.i32()?)
            };
            rango(i, n).map(|k| self.generico(k)).collect()
        };
        f().unwrap_or_default()
    }
    fn generico(&self, k: usize) -> Res<String> {
        let mut l = self.lector(self.genericos, k)?;
        indice(&mut l, if self.version >= 100 { self.w.cont } else { 4 })?;
        self.texto(l.u32()?)
    }
    fn interfaz(&self, k: usize) -> Res<i32> {
        indice(&mut self.lector(self.interfaces, k)?, self.w.tipo)
    }
    /// Cadenas literales del programa, en orden.
    pub fn literales(&self) -> Vec<String> {
        let d = &self.b[self.literales_datos.pos..self.literales_datos.pos + self.literales_datos.largo];
        let uno = |k: usize| -> Res<String> {
            let mut l = self.lector(self.literales, k)?;
            let (i, n) = if self.version >= 100 {
                // Solo posiciones: el largo es la distancia a la siguiente.
                let i = l.u32()? as usize;
                (i, self.lector(self.literales, k + 1)?.u32()? as usize)
            } else {
                let n = l.u32()? as usize;
                let i = l.u32()? as usize;
                (i, i.saturating_add(n))
            };
            Ok(String::from_utf8_lossy(d.get(i..n).ok_or("literal fuera de su tabla")?).into_owned())
        };
        (0..self.literales.cuenta).filter_map(|k| uno(k).ok()).collect()
    }
}

/// Método con su dirección en el ejecutable.
#[derive(Clone, Debug, PartialEq)]
pub struct Nativo {
    /// Dirección virtual, con la base preferida incluida.
    pub direccion: u64,
    pub imagen: String,
    pub tipo: String,
    pub nombre: String,
    pub firma: String,
}
pub struct Programa {
    pub md: Metadatos,
    pub bin: Binario,
    pub imagenes: Vec<Imagen>,
    /// Por imagen: tabla de direcciones y número de entradas.
    modulos: Vec<Option<(u64, usize)>>,
    /// Tabla de tipos, tabla de posiciones de campos.
    tipos: (u64, usize),
    posiciones: u64,
    nombres: Vec<(String, String)>,
}
impl Programa {
    pub fn nuevo(md: Metadatos, bin: Binario) -> Res<Self> {
        let imagenes = md.imagenes()?;
        let w = bin.ancho as u64;
        // 1. Módulos: una estructura que empieza por el puntero al nombre de la imagen, el número de métodos y su tabla.
        let mut en: HashMap<u64, usize> = HashMap::new();
        for (k, i) in imagenes.iter().enumerate() {
            let t = [i.nombre.as_bytes(), b"\0"].concat();
            let f = memchr::memmem::Finder::new(&t);
            for s in bin.tramos.iter() {
                en.extend(f.find_iter(&s.datos).map(|p| (s.va + p as u64, k)));
            }
        }
        let palabras = |s: &super::binario::Tramo| -> Vec<(u64, u64)> {
            // Solo interesan pares (dirección, valor) que apunten a un nombre o que igualen el número de tipos.
            let n = md.n_tipos() as u64;
            s.datos.chunks_exact(bin.ancho).enumerate().filter_map(|(k, c)| {
                let v = c.iter().rev().fold(0, |v, x| v << 8 | *x as u64);
                (v == n || en.contains_key(&v)).then_some((s.va + k as u64 * w, v))
            }).collect()
        };
        let hallados: Vec<(u64, u64)> = bin.tramos.par_iter().filter(|s| s.va.is_multiple_of(w)).flat_map(palabras).collect();
        let mut modulos = vec![None; imagenes.len()];
        for (va, v) in &hallados {
            let Some(k) = en.get(v) else { continue };
            let (Ok(n), Ok(t)) = (bin.entrada(*va, 1), bin.entrada(*va, 2)) else { continue };
            let n = n as u32 as usize;
            if n <= md.metodos.cuenta && (n == 0 || bin.bytes(t, n * bin.ancho).is_ok()) && modulos[*k].is_none_or(|(_, m)| m < n) {
                modulos[*k] = Some((t, n));
            }
        }
        // 2. Registro de metadatos: el número de tipos aparece dos veces, cada una con su tabla.
        let atras = if md.version >= 100 { 2 } else { 4 };
        let mut registro = None;
        for (va, _) in hallados.iter().filter(|x| x.1 == md.n_tipos() as u64) {
            let lee = |k: i64| bin.palabra(va.wrapping_add_signed(k * w as i64));
            let (Ok(p), Ok(n2), Ok(p2), Ok(nt), Ok(pt)) = (lee(1), lee(2), lee(3), lee(-atras), lee(1 - atras)) else { continue };
            let nt = nt as u32 as usize;
            if n2 as usize == md.n_tipos() && bin.valida(p) && bin.valida(p2) && nt > 0 && bin.bytes(pt, nt.saturating_mul(bin.ancho)).is_ok() && bin.entrada(pt, 0).is_ok_and(|x| bin.valida(x)) {
                registro = Some(((pt, nt), p));
                break;
            }
        }
        let (tipos, posiciones) = registro.ok_or("no se encuentra el registro de tipos en el ejecutable (¿empaquetado o de otra compilación?)")?;
        let mut p = Programa { md, bin, imagenes, modulos, tipos, posiciones, nombres: vec![] };
        p.nombres = (0..p.md.n_tipos()).into_par_iter().map(|k| p.nombre_largo(k, 0)).collect();
        Ok(p)
    }
    /// Espacio de nombres y nombre, con los tipos que lo contienen delante.
    fn nombre_largo(&self, k: usize, prof: usize) -> (String, String) {
        let Ok(t) = self.md.tipo(k) else { return Default::default() };
        // El tipo que lo contiene se da por su entrada en la tabla de tipos.
        let padre = (t.declarante >= 0 && prof < 16).then(|| self.definicion(t.declarante)).flatten().filter(|p| *p != k);
        match padre {
            Some(p) => {
                let (e, n) = self.nombre_largo(p, prof + 1);
                (e, format!("{n}.{}", t.nombre))
            }
            None => (t.espacio, t.nombre),
        }
    }
    fn direccion_tipo(&self, i: i32) -> Res<u64> {
        let i = us(i)?;
        if i >= self.tipos.1 {
            return Err("tipo fuera de la tabla".into());
        }
        self.bin.entrada(self.tipos.0, i)
    }
    /// Il2CppType: dato, atributos y código de tipo.
    fn leer_tipo(&self, va: u64) -> Res<(u64, u16, u8, u8)> {
        let w = self.bin.ancho as u64;
        let b = self.bin.bytes(va.wrapping_add(w), 4)?;
        Ok((self.bin.palabra(va)?, u16::from_le_bytes([b[0], b[1]]), b[2], b[3]))
    }
    /// Índice de la definición, si el tipo es una clase o estructura sin argumentos.
    fn definicion(&self, i: i32) -> Option<usize> {
        let (d, _, c, _) = self.leer_tipo(self.direccion_tipo(i).ok()?).ok()?;
        matches!(c, 0x11 | 0x12).then_some(d as u32 as usize)
    }
    pub fn nombre_tipo(&self, i: i32) -> String {
        self.direccion_tipo(i).and_then(|v| self.nombre_en(v, 0)).unwrap_or_else(|_| "?".into())
    }
    fn nombre_def(&self, k: usize) -> Res<String> {
        let (e, n) = self.nombres.get(k).ok_or("definición inexistente")?;
        Ok(if e.is_empty() { n.clone() } else { format!("{e}.{n}") })
    }
    fn nombre_en(&self, va: u64, prof: usize) -> Res<String> {
        if prof > 24 {
            return Err("tipo demasiado anidado".into());
        }
        let (d, _, c, bits) = self.leer_tipo(va)?;
        let t = match c {
            0x01 => "void".into(), 0x02 => "bool".into(), 0x03 => "char".into(), 0x04 => "sbyte".into(), 0x05 => "byte".into(), 0x06 => "short".into(), 0x07 => "ushort".into(), 0x08 => "int".into(), 0x09 => "uint".into(),
            0x0a => "long".into(), 0x0b => "ulong".into(), 0x0c => "float".into(), 0x0d => "double".into(), 0x0e => "string".into(), 0x16 => "TypedReference".into(), 0x18 => "IntPtr".into(), 0x19 => "UIntPtr".into(), 0x1c => "object".into(),
            0x0f => format!("{}*", self.nombre_en(d, prof + 1)?),
            0x1d => format!("{}[]", self.nombre_en(d, prof + 1)?),
            0x14 => {
                let e = self.nombre_en(self.bin.palabra(d)?, prof + 1)?;
                let r = self.bin.bytes(d + self.bin.ancho as u64, 1)?[0].clamp(1, 32) as usize;
                format!("{e}[{}]", ",".repeat(r - 1))
            }
            0x11 | 0x12 => self.nombre_def(d as u32 as usize)?,
            0x13 | 0x1e => self.md.generico(d as u32 as usize)?,
            0x15 => {
                // Il2CppGenericClass: tipo base y argumentos de la clase.
                let base = self.nombre_en(self.bin.palabra(d)?, prof + 1)?;
                let a = self.argumentos(self.bin.entrada(d, 1)?, prof)?;
                con_argumentos(&base, &a)
            }
            0x1b => "puntero a función".into(),
            n => return Err(format!("código de tipo {n:#x}")),
        };
        // Los cinco bits bajos cuentan los modificadores; el siguiente marca el paso por referencia.
        Ok(if bits & 0x20 != 0 { format!("ref {t}") } else { t })
    }
    fn argumentos(&self, inst: u64, prof: usize) -> Res<Vec<String>> {
        let n = self.bin.u32(inst)? as usize;
        if n > 64 {
            return Err("demasiados argumentos genéricos".into());
        }
        let v = self.bin.entrada(inst, 1)?;
        (0..n).map(|k| self.nombre_en(self.bin.entrada(v, k)?, prof + 1)).collect()
    }
    pub fn direccion(&self, imagen: usize, m: &Metodo) -> Option<u64> {
        let (t, n) = self.modulos[imagen]?;
        if m.fila >= n {
            return None;
        }
        // Los genéricos y abstractos no tienen código propio: su entrada es cero.
        let mut v = self.bin.entrada(t, m.fila).ok().filter(|v| *v != 0)?;
        // En ARM de 32 bits el bit 0 indica modo Thumb.
        if self.bin.maquina == "Arm" {
            v &= !1;
        }
        self.bin.codigo(v).then_some(v)
    }
    /// Los métodos con dirección, por orden de imagen y tipo.
    pub fn metodos(&self) -> Vec<Nativo> {
        self.imagenes.par_iter().enumerate().flat_map_iter(|(k, i)| {
            i.tipos.clone().filter_map(|t| self.md.tipo(t).ok().map(|x| (t, x))).flat_map(move |(t, x)| {
                let tipo = self.nombre_def(t).unwrap_or_default();
                x.metodos.filter_map(move |m| {
                    let m = self.md.metodo(m, i).ok()?;
                    let direccion = self.direccion(k, &m)?;
                    Some(Nativo { direccion, imagen: i.nombre.clone(), tipo: tipo.clone(), firma: self.firma(&m), nombre: m.nombre })
                })
            })
        }).collect()
    }
    fn firma(&self, m: &Metodo) -> String {
        let p: Vec<String> = m.params.iter().map(|(n, t)| format!("{} {n}", self.nombre_tipo(*t))).collect();
        let g = self.md.genericos(m.generico);
        let g = if g.is_empty() { String::new() } else { format!("<{}>", g.join(", ")) };
        format!("{} {}{g}({})", self.nombre_tipo(m.retorno), m.nombre, p.join(", "))
    }
    /// Declaraciones de una imagen, al estilo de C#, con la posición de cada campo y la dirección relativa de cada método.
    pub fn declaraciones(&self, k: usize) -> String {
        let i = &self.imagenes[k];
        let mut s = format!("// {}\n", i.nombre);
        for t in i.tipos.clone() {
            if let Err(e) = self.declaracion(k, t, &mut s) {
                _ = writeln!(s, "// tipo {t}: {e}");
            }
        }
        s
    }
    fn declaracion(&self, k: usize, t: usize, s: &mut String) -> Res<()> {
        let x = self.md.tipo(t)?;
        let (e, n) = &self.nombres[t];
        let g = self.md.genericos(x.generico);
        let nombre = if g.is_empty() { n.clone() } else { con_argumentos(n, &g) };
        let clase = if x.marcas & 0x20 != 0 { "interface" } else if x.enumerado { "enum" } else if x.por_valor { "struct" } else { "class" };
        let v = match x.marcas & 7 { 1 | 2 => "public ", 3 => "private ", 4 => "protected ", 5 => "internal ", 6 => "private protected ", 7 => "protected internal ", _ => "internal " };
        let extra = match (clase, x.marcas & 0x80 != 0, x.marcas & 0x100 != 0) { ("class", true, true) => "static ", ("class", true, _) => "abstract ", ("class", _, true) => "sealed ", _ => "" };
        let mut bases = vec![];
        if x.padre >= 0 && clase == "class" {
            bases.push(self.nombre_tipo(x.padre));
            bases.retain(|b| b != "object" && b != "System.Object");
        }
        for h in x.interfaces.clone() {
            bases.push(self.nombre_tipo(self.md.interfaz(h)?));
        }
        let bases = if bases.is_empty() { String::new() } else { format!(" : {}", bases.join(", ")) };
        _ = writeln!(s, "\n{}{v}{extra}{clase} {nombre}{bases}\n{{", if e.is_empty() { String::new() } else { format!("// espacio de nombres {e}\n") });
        let tabla = self.bin.entrada(self.posiciones, t).unwrap_or(0);
        for (h, c) in x.campos.clone().enumerate() {
            let c = self.md.campo(c)?;
            let atr = self.direccion_tipo(c.tipo).and_then(|v| self.leer_tipo(v)).map_or(0, |x| x.1);
            let v = match atr & 7 { 1 => "private ", 2 => "private protected ", 3 => "internal ", 4 => "protected ", 5 => "protected internal ", 6 => "public ", _ => "" };
            let m = if atr & 0x40 != 0 { "const " } else if atr & 0x10 != 0 { "static " } else { "" };
            let pos = if atr & 0x50 == 0 && tabla != 0 { self.bin.u32(tabla.wrapping_add(h as u64 * 4)).map_or(String::new(), |p| format!(" // {p:#x}")) } else { String::new() };
            _ = writeln!(s, "    {v}{m}{} {};{pos}", self.nombre_tipo(c.tipo), c.nombre);
        }
        if !x.campos.is_empty() && !x.metodos.is_empty() {
            s.push('\n');
        }
        for m in x.metodos.clone() {
            let m = self.md.metodo(m, &self.imagenes[k])?;
            let v = match m.marcas & 7 { 1 => "private ", 2 => "private protected ", 3 => "internal ", 4 => "protected ", 5 => "protected internal ", 6 => "public ", _ => "" };
            let o = match m.marcas { f if f & 0x10 != 0 => "static ", f if f & 0x400 != 0 => "abstract ", f if f & 0x140 == 0x40 => "override ", f if f & 0x140 == 0x140 => "virtual ", _ => "" };
            let d = self.direccion(k, &m).map_or("sin dirección".into(), |d| format!("RVA {:#x}", d - self.bin.base.min(d)));
            _ = writeln!(s, "    {v}{o}{}; // {d}", self.firma(&m));
        }
        s.push_str("}\n");
        Ok(())
    }
}
/// `List`1` y [int] dan `List<int>`.
fn con_argumentos(base: &str, a: &[String]) -> String {
    let b = match base.rfind('`') {
        Some(i) if base[i + 1..].bytes().all(|c| c.is_ascii_digit()) => &base[..i],
        _ => base,
    };
    format!("{b}<{}>", a.join(", "))
}
