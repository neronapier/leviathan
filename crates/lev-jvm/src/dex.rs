//! Lector del formato DEX y traducción del bytecode de Dalvik a la representación intermedia común.
use crate::clase::VarLocal;
use crate::ir::*;
use crate::lector::*;
use crate::modelo::*;
use crate::tipos::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use crate::renombrar::Mapa;
use std::sync::{Arc, OnceLock};

const MAX_INSTS: usize = 1_000_000;
const SIN: u32 = u32::MAX;

#[derive(Debug)]
struct Texto {
    crudo: Arc<[u16]>,
    nom: Nom,
}

/// Tablas de un DEX, compartidas por todos sus métodos.
#[derive(Debug, Default)]
struct Dex {
    b: Vec<u8>,
    textos: Vec<Texto>,
    tipos: Vec<Option<Tipo>>,
    protos: Vec<Option<(Nom, DescM)>>,
    campos: Vec<(u32, u32, u32)>,
    metodos: Vec<(u32, u32, u32)>,
    sitios: Vec<u32>,
    asas: Vec<(u32, u32)>,
    /// Nombres nuevos para lo que citan las instrucciones; se pone cuando ya está todo leído.
    mapa: OnceLock<Arc<Mapa>>,
}

#[derive(Debug)]
pub struct CodigoDex {
    dex: Arc<Dex>,
    registros: u32,
    entradas: u32,
    /// Posición del código en el archivo y tamaño en unidades de 16 bits.
    ini: usize,
    tam: usize,
    intentos: u32,
    depuracion: u32,
}

impl Dex {
    fn texto(&self, i: u32) -> R<Nom> {
        self.textos.get(i as usize).map(|t| t.nom.clone()).ok_or_else(|| format!("cadena {i} inexistente"))
    }
    fn tipo(&self, i: u32) -> R<Tipo> {
        let t = self.tipo_leido(i)?;
        Ok(match self.mapa.get() { Some(m) => m.tipo(&t), None => t })
    }
    fn tipo_leido(&self, i: u32) -> R<Tipo> {
        self.tipos.get(i as usize).cloned().flatten().ok_or_else(|| format!("tipo {i} no válido"))
    }
    fn nombre(&self, i: u32) -> R<Nom> {
        self.tipo(i)?.nombre_clase().cloned().ok_or_else(|| format!("el tipo {i} no es una clase"))
    }
    fn proto(&self, i: u32) -> R<(Nom, DescM)> {
        let p = self.proto_leido(i)?;
        Ok(match self.mapa.get() { Some(m) => (m.texto(&p.0), m.desc(&p.1)), None => p.clone() })
    }
    fn proto_leido(&self, i: u32) -> R<&(Nom, DescM)> {
        self.protos.get(i as usize).and_then(|p| p.as_ref()).ok_or_else(|| format!("prototipo {i} no válido"))
    }
    fn campo(&self, i: u32) -> R<RefC> {
        let (c, t, n) = *self.campos.get(i as usize).ok_or("campo inexistente")?;
        let clase = self.tipo_leido(c)?.nombre_clase().cloned().ok_or_else(|| format!("el tipo {c} no es una clase"))?;
        let r = RefC { clase, nombre: self.texto(n)?, tipo: self.tipo_leido(t)? };
        Ok(match self.mapa.get() { Some(m) => m.ref_c(r), None => r })
    }
    fn metodo(&self, i: u32, interfaz: bool) -> R<RefM> {
        let (c, p, n) = *self.metodos.get(i as usize).ok_or("método inexistente")?;
        let (desc, tipo) = self.proto_leido(p)?.clone();
        let r = RefM { clase: self.tipo_leido(c)?, nombre: self.texto(n)?, desc, tipo, interfaz };
        Ok(match self.mapa.get() { Some(m) => m.ref_m(r), None => r })
    }
    fn asa(&self, i: u32) -> R<Asa> {
        let (t, x) = *self.asas.get(i as usize).ok_or("asa de método inexistente")?;
        Ok(match t {
            0..=3 => Asa::Campo([4, 2, 3, 1][t as usize], Arc::new(self.campo(x)?)),
            4..=8 => Asa::Metodo([6, 5, 8, 7, 9][t as usize - 4], Arc::new(self.metodo(x, t == 8)?)),
            _ => return Err("asa de método de tipo desconocido".into()),
        })
    }
    fn dinamica(&self, i: u32) -> R<Dinamica> {
        let off = *self.sitios.get(i as usize).ok_or("sitio de llamada inexistente")?;
        let mut l = Lector::en(&self.b, off as usize);
        let Valor::Lista(v) = lista(&mut l, self, 0)? else { return Err("sitio de llamada no válido".into()) };
        let [Valor::Asa(a), Valor::Texto(n), Valor::Proto(p), args @ ..] = &v[..] else {
            return Err("sitio de llamada no válido".into());
        };
        Ok(Dinamica {
            nombre: self.texto(*n)?,
            desc: self.proto(*p)?.0,
            arranque: self.asa(*a)?,
            args: args
                .iter()
                .map(|v| {
                    Ok(match v {
                        Valor::Asa(a) => Constante::Asa(self.asa(*a)?),
                        Valor::Proto(p) => Constante::TipoMetodo(self.proto(*p)?.0),
                        v => Constante::Lit(v.literal(self).ok_or("argumento de arranque no válido")?),
                    })
                })
                .collect::<R<_>>()?,
        })
    }
}

// -------------------------------------------------------------------- lectura

/// Valor codificado (`encoded_value`).
#[derive(Clone, Debug)]
enum Valor {
    Ent(i32, Tipo),
    Long(i64),
    Float(u32),
    Double(u64),
    Proto(u32),
    Asa(u32),
    Texto(u32),
    Tipo(u32),
    Campo,
    Metodo(u32),
    Enum(u32),
    Lista(Vec<Valor>),
    Anot(u32, Vec<(Nom, Valor)>),
    Nulo,
}

impl Valor {
    fn literal(&self, d: &Dex) -> Option<Lit> {
        Some(match self {
            Valor::Ent(v, _) => Lit::Int(*v),
            Valor::Long(v) => Lit::Long(*v),
            Valor::Float(v) => Lit::Float(*v),
            Valor::Double(v) => Lit::Double(*v),
            Valor::Texto(i) => Lit::Cadena(d.textos.get(*i as usize)?.crudo.clone()),
            Valor::Tipo(i) => Lit::Clase(d.tipo(*i).ok()?),
            Valor::Nulo => Lit::Nulo,
            _ => return None,
        })
    }
    fn anotado(&self, d: &Dex) -> R<ValorAnot> {
        Ok(match self {
            Valor::Ent(v, t) => ValorAnot::Lit(Lit::Int(*v), t.clone()),
            Valor::Long(v) => ValorAnot::Lit(Lit::Long(*v), Tipo::Long),
            Valor::Float(v) => ValorAnot::Lit(Lit::Float(*v), Tipo::Float),
            Valor::Double(v) => ValorAnot::Lit(Lit::Double(*v), Tipo::Double),
            Valor::Texto(_) => ValorAnot::Lit(self.literal(d).ok_or("cadena de anotación")?, Tipo::cadena()),
            Valor::Tipo(_) => ValorAnot::Lit(self.literal(d).ok_or("clase de anotación")?, Tipo::clase("java/lang/Class")),
            Valor::Enum(i) => {
                let c = d.campo(*i)?;
                ValorAnot::Enum(c.tipo, c.nombre)
            }
            Valor::Lista(v) => ValorAnot::Lista(v.iter().map(|x| x.anotado(d)).collect::<R<_>>()?),
            Valor::Anot(t, v) => ValorAnot::Anot(anot(d, *t, v)?),
            _ => return Err("valor de anotación no representable".into()),
        })
    }
    fn textos(&self, d: &Dex) -> Vec<Option<Nom>> {
        let Valor::Lista(v) = self else { return vec![] };
        v.iter().map(|x| if let Valor::Texto(i) = x { d.texto(*i).ok() } else { None }).collect()
    }
    fn clases(&self, d: &Dex) -> Vec<Nom> {
        let Valor::Lista(v) = self else { return vec![] };
        v.iter().filter_map(|x| if let Valor::Tipo(i) = x { d.nombre(*i).ok() } else { None }).collect()
    }
}

fn anot(d: &Dex, t: u32, v: &[(Nom, Valor)]) -> R<Anot> {
    Ok(Anot { tipo: d.tipo(t)?, valores: v.iter().map(|(n, x)| Ok((n.clone(), x.anotado(d)?))).collect::<R<_>>()? })
}

fn valor(l: &mut Lector, d: &Dex, prof: u32) -> R<Valor> {
    if prof > 16 {
        return Err("valor demasiado anidado".into());
    }
    let c = l.u1()?;
    let (t, n) = (c & 0x1f, (c >> 5) as usize);
    let mut leer = |signo: bool| -> R<u64> {
        let b = l.bytes(n + 1)?;
        let mut v = if signo && b[n] & 0x80 != 0 { u64::MAX } else { 0 };
        for x in b.iter().rev() {
            v = v << 8 | *x as u64;
        }
        Ok(v)
    };
    Ok(match t {
        0 => Valor::Ent(leer(true)? as i8 as i32, Tipo::Byte),
        2 => Valor::Ent(leer(true)? as i16 as i32, Tipo::Short),
        3 => Valor::Ent(leer(false)? as u16 as i32, Tipo::Char),
        4 => Valor::Ent(leer(true)? as i32, Tipo::Int),
        6 => Valor::Long(leer(true)? as i64),
        // Los reales se rellenan con ceros por la derecha.
        0x10 => Valor::Float((leer(false)? as u32) << (8 * (3 - n.min(3)))),
        0x11 => Valor::Double(leer(false)? << (8 * (7 - n))),
        0x15 => Valor::Proto(leer(false)? as u32),
        0x16 => Valor::Asa(leer(false)? as u32),
        0x17 => Valor::Texto(leer(false)? as u32),
        0x18 => Valor::Tipo(leer(false)? as u32),
        0x19 => {
            leer(false)?;
            Valor::Campo
        },
        0x1a => Valor::Metodo(leer(false)? as u32),
        0x1b => Valor::Enum(leer(false)? as u32),
        0x1c => lista(l, d, prof + 1)?,
        0x1d => {
            let (t, v) = anot_cod(l, d, prof + 1)?;
            Valor::Anot(t, v)
        }
        0x1e => Valor::Nulo,
        0x1f => Valor::Ent((n != 0) as i32, Tipo::Bool),
        _ => return Err(format!("valor codificado de tipo {t:#x} desconocido")),
    })
}

fn lista(l: &mut Lector, d: &Dex, prof: u32) -> R<Valor> {
    let n = l.uleb()?;
    let mut v = vec![];
    for _ in 0..n {
        v.push(valor(l, d, prof)?);
    }
    Ok(Valor::Lista(v))
}

type AnotCod = (u32, Vec<(Nom, Valor)>);

fn anot_cod(l: &mut Lector, d: &Dex, prof: u32) -> R<AnotCod> {
    let (t, n) = (l.uleb()?, l.uleb()?);
    let mut v = vec![];
    for _ in 0..n {
        let k = d.texto(l.uleb()?)?;
        v.push((k, valor(l, d, prof)?));
    }
    Ok((t, v))
}

/// Gasto permitido al seguir desplazamientos: varias entradas pueden apuntar a los mismos datos.
struct Saldo(usize);
impl Saldo {
    fn gastar(&mut self, n: usize) -> R<()> {
        self.0 = self.0.checked_sub(n).ok_or("el DEX repite demasiados datos")?;
        Ok(())
    }
}

/// Lee todas las clases de un DEX (o de un contenedor DEX 041).
pub fn leer(b: &[u8]) -> R<(Vec<Clase>, Vec<String>)> {
    let (mut clases, mut notas) = (vec![], vec![]);
    let mut p = 0;
    for _ in 0..1000 {
        let n = leer_uno(b, p, &mut clases, &mut notas)?;
        // Un DEX 041 puede llevar varios seguidos con desplazamientos comunes.
        if n == 0 || !b.get(p + n..).is_some_and(|r| r.starts_with(b"dex\n041")) {
            break;
        }
        p += n;
    }
    Ok((clases, notas))
}

fn leer_uno(b: &[u8], base: usize, clases: &mut Vec<Clase>, notas: &mut Vec<String>) -> R<usize> {
    let mut l = Lector::en(b, base);
    if l.bytes(4)? != b"dex\n" {
        return Err("no es un archivo DEX".into());
    }
    let mut l = Lector::en(b, base + 32);
    let tam = l.l4()? as usize;
    l.l4()?;
    if l.l4()? != 0x1234_5678 {
        return Err("DEX con orden de bytes no admitido".into());
    }
    l.bytes(8)?;
    let mapa = l.l4()? as usize;
    let mut tabla = |ancho: usize| -> R<(usize, usize)> {
        let (n, off) = (l.l4()? as usize, l.l4()? as usize);
        if n > 0 && n.checked_mul(ancho).and_then(|x| x.checked_add(off)).is_none_or(|f| f > b.len()) {
            return Err("tabla del DEX fuera del archivo".into());
        }
        Ok((n, off))
    };
    let (textos, tipos, protos, campos, metodos, defs) = (tabla(4)?, tabla(4)?, tabla(12)?, tabla(8)?, tabla(8)?, tabla(32)?);
    let mut s = Saldo(b.len().saturating_mul(8).saturating_add(1 << 20));
    let mut d = Dex { b: b.to_vec(), ..Default::default() };
    let mut l = Lector::en(b, textos.1);
    for _ in 0..textos.0 {
        let off = l.l4()? as usize;
        let mut x = Lector::en(b, off);
        x.uleb()?;
        let r = b.get(x.p..).ok_or("cadena fuera del archivo")?;
        let r = &r[..r.iter().position(|c| *c == 0).ok_or("cadena sin terminar")?];
        s.gastar(r.len() + 1)?;
        d.textos.push(Texto { crudo: mutf8(r).into(), nom: mutf8_texto(r).into() });
    }
    let mut l = Lector::en(b, tipos.1);
    for _ in 0..tipos.0 {
        let i = l.l4()?;
        let t = d.textos.get(i as usize).map(|t| t.nom.clone());
        s.gastar(t.as_ref().map_or(0, |t| t.len()))?;
        d.tipos.push(t.and_then(|t| tipo_desc(&t)));
    }
    let mut l = Lector::en(b, protos.1);
    for _ in 0..protos.0 {
        let (_, ret, off) = (l.l4()?, l.l4()?, l.l4()? as usize);
        let args = lista_tipos(b, off, &mut s)?;
        let p = (|| {
            let m = DescM { args: args.iter().map(|t| d.tipo(*t)).collect::<R<_>>()?, ret: d.tipo(ret)? };
            if m.args.len() > 255 || m.args.contains(&Tipo::Void) {
                return Err("prototipo no válido".to_string());
            }
            let mut o = String::from("(");
            m.args.iter().for_each(|t| a_desc(t, &mut o));
            o.push(')');
            a_desc(&m.ret, &mut o);
            Ok((Nom::from(o), m))
        })();
        if let Ok(p) = &p {
            s.gastar(p.0.len())?;
        }
        d.protos.push(p.ok());
    }
    let mut l = Lector::en(b, campos.1);
    for _ in 0..campos.0 {
        d.campos.push((l.l2()? as u32, l.l2()? as u32, l.l4()?));
    }
    let mut l = Lector::en(b, metodos.1);
    for _ in 0..metodos.0 {
        d.metodos.push((l.l2()? as u32, l.l2()? as u32, l.l4()?));
    }
    // Sitios de llamada y asas: solo aparecen en el mapa.
    if mapa != 0 {
        let mut l = Lector::en(b, mapa);
        for _ in 0..l.l4()?.min(64) {
            let (t, _, n, off) = (l.l2()?, l.l2()?, l.l4()?, l.l4()? as usize);
            let mut x = Lector::en(b, off);
            match t {
                7 => {
                    for _ in 0..n {
                        d.sitios.push(x.l4()?);
                    }
                }
                8 => {
                    for _ in 0..n {
                        let (t, _, i, _) = (x.l2()?, x.l2()?, x.l2()?, x.l2()?);
                        d.asas.push((t as u32, i as u32));
                    }
                }
                _ => {}
            }
        }
    }
    let d = Arc::new(d);
    let mut l = Lector::en(b, defs.1);
    for i in 0..defs.0 {
        let mut c = [0u32; 8];
        for x in &mut c {
            *x = l.l4()?;
        }
        match clase(&d, &c, &mut s) {
            Ok(c) => clases.push(c),
            Err(e) => notas.push(format!("clase {} del DEX ilegible: {e}", d.nombre(c[0]).map(|n| n.to_string()).unwrap_or_else(|_| i.to_string()))),
        }
    }
    Ok(tam)
}

fn lista_tipos(b: &[u8], off: usize, s: &mut Saldo) -> R<Vec<u32>> {
    if off == 0 {
        return Ok(vec![]);
    }
    let mut l = Lector::en(b, off);
    let n = l.l4()? as usize;
    if n > l.resto() / 2 {
        return Err("lista de tipos fuera del archivo".into());
    }
    s.gastar(2 * n)?;
    (0..n).map(|_| l.l2().map(|x| x as u32)).collect()
}

/// Anotaciones de un conjunto: visibilidad, tipo y valores.
fn conjunto(d: &Dex, off: u32, s: &mut Saldo) -> R<Vec<(u8, AnotCod)>> {
    let mut v = vec![];
    if off == 0 {
        return Ok(v);
    }
    let mut l = Lector::en(&d.b, off as usize);
    for _ in 0..l.l4()? {
        let mut x = Lector::en(&d.b, l.l4()? as usize);
        let ini = x.p;
        let vis = x.u1()?;
        let a = anot_cod(&mut x, d, 0)?;
        s.gastar(x.p - ini + 4)?;
        v.push((vis, a));
    }
    Ok(v)
}

/// Separa las anotaciones del sistema (nombre corto y valores) de las del programa.
fn separar(d: &Dex, v: Vec<(u8, AnotCod)>, otras: &mut Vec<Anot>, avisos: &mut Vec<String>) -> Vec<(Nom, Vec<(Nom, Valor)>)> {
    let mut sis = vec![];
    for (_, (t, val)) in v {
        let corto = d.nombre(t).ok().and_then(|n| n.strip_prefix("dalvik/annotation/").map(Nom::from));
        match corto {
            Some(n) if matches!(&*n, "Signature" | "Throws" | "InnerClass" | "EnclosingClass" | "EnclosingMethod" | "MemberClasses" | "AnnotationDefault" | "MethodParameters" | "Record" | "PermittedSubclasses" | "NestHost" | "NestMembers" | "SourceDebugExtension") => sis.push((n, val)),
            _ => match anot(d, t, &val) {
                Ok(a) => otras.push(a),
                Err(e) => avisos.push(format!("anotación ilegible: {e}")),
            },
        }
    }
    sis
}

fn campo_de<'a>(v: &'a [(Nom, Valor)], n: &str) -> Option<&'a Valor> {
    v.iter().find(|x| &*x.0 == n).map(|x| &x.1)
}

/// La firma genérica viene troceada en una lista de cadenas.
fn firma(d: &Dex, v: &[(Nom, Valor)]) -> Option<Nom> {
    let t: String = campo_de(v, "value")?.textos(d).into_iter().collect::<Option<Vec<_>>>()?.concat();
    Some(t.into())
}

fn clase(d: &Arc<Dex>, c: &[u32; 8], s: &mut Saldo) -> R<Clase> {
    let mut cl = Clase { nombre: Nom0(d.nombre(c[0])?), acceso: c[1] & 0xffff, version: 52, dex: true, ..Default::default() };
    if c[2] != SIN {
        cl.superc = Some(d.nombre(c[2])?);
    }
    for t in lista_tipos(&d.b, c[3] as usize, s)? {
        cl.interfaces.push(d.nombre(t)?);
    }
    let mut avisos = vec![];
    // Anotaciones.
    let (mut an_campo, mut an_met, mut an_par): (HashMap<u32, u32>, HashMap<u32, u32>, HashMap<u32, u32>) = Default::default();
    let mut defectos: Vec<(Nom, Valor)> = vec![];
    if c[5] != 0 {
        let r = (|| {
            let mut l = Lector::en(&d.b, c[5] as usize);
            let (de_clase, nf, nm, np) = (l.l4()?, l.l4()?, l.l4()?, l.l4()?);
            for (n, m) in [(nf, &mut an_campo), (nm, &mut an_met), (np, &mut an_par)] {
                for _ in 0..n {
                    let (i, off) = (l.l4()?, l.l4()?);
                    m.insert(i, off);
                }
            }
            for (n, v) in separar(d, conjunto(d, de_clase, s)?, &mut cl.anots, &mut avisos) {
                let val = campo_de(&v, "value");
                match &*n {
                    "Signature" => cl.firma = firma(d, &v),
                    "InnerClass" => {
                        let simple = match campo_de(&v, "name") {
                            Some(Valor::Texto(i)) => Some(d.texto(*i)?),
                            _ => None,
                        };
                        let acceso = match campo_de(&v, "accessFlags") {
                            Some(Valor::Ent(x, _)) => *x as u32,
                            _ => 0,
                        };
                        cl.internas.push(Interna { nombre: cl.nombre.0.clone(), externa: None, simple, acceso });
                    }
                    "EnclosingClass" => {
                        if let Some(Valor::Tipo(t)) = val {
                            cl.encierra = Some((d.nombre(*t)?, None));
                        }
                    }
                    "EnclosingMethod" => {
                        if let Some(Valor::Metodo(m)) = val {
                            let m = d.metodo(*m, false)?;
                            cl.encierra = m.clase.nombre_clase().map(|c| (c.clone(), Some((m.nombre.clone(), m.desc.clone()))));
                        }
                    }
                    "PermittedSubclasses" => cl.permitidas = val.map(|v| v.clases(d)).unwrap_or_default(),
                    "AnnotationDefault" => {
                        if let Some(Valor::Anot(_, v)) = val {
                            defectos = v.clone();
                        }
                    }
                    "Record" => cl.componentes = Some(componentes(d, &v)?),
                    _ => {}
                }
            }
            R::Ok(())
        })();
        if let Err(e) = r {
            avisos.push(format!("anotaciones ilegibles: {e}"));
        }
    }
    // Clase miembro: `EnclosingClass` con nombre. Las anónimas y locales conservan `encierra`.
    if let (Some(i), Some((e, None))) = (cl.internas.first_mut(), &cl.encierra) {
        if i.simple.is_some() {
            i.externa = Some(e.clone());
            cl.encierra = None;
        }
    }
    // Miembros.
    let mut estaticos = vec![];
    if c[6] != 0 {
        let mut l = Lector::en(&d.b, c[6] as usize);
        let ini = l.p;
        let n = [l.uleb()?, l.uleb()?, l.uleb()?, l.uleb()?];
        for (k, n) in n[..2].iter().enumerate() {
            let mut i = 0u32;
            for _ in 0..*n {
                i = i.wrapping_add(l.uleb()?);
                let acceso = l.uleb()? & 0xffff;
                let f = d.campo(i)?;
                if k == 0 {
                    estaticos.push(cl.campos.len());
                }
                let mut f = Campo { nombre: f.nombre, desc: f.tipo, acceso, firma: None, valor: None, kotlin: None, anots: vec![] };
                if let Some(off) = an_campo.get(&i) {
                    match conjunto(d, *off, s) {
                        Ok(v) => {
                            for (n, v) in separar(d, v, &mut f.anots, &mut avisos) {
                                if &*n == "Signature" {
                                    f.firma = firma(d, &v);
                                }
                            }
                        }
                        Err(e) => avisos.push(format!("campo {}: anotaciones ilegibles: {e}", f.nombre)),
                    }
                }
                cl.campos.push(f);
            }
        }
        for n in &n[2..] {
            let mut i = 0u32;
            for _ in 0..*n {
                i = i.wrapping_add(l.uleb()?);
                let acceso = l.uleb()? & 0xffff;
                let off = l.uleb()?;
                let m = d.metodo(i, false)?;
                let mut m = Metodo {
                    nombre: m.nombre,
                    desc: m.desc,
                    tipo: m.tipo,
                    acceso,
                    firma: None,
                    lanza: vec![],
                    anots: vec![],
                    anots_param: vec![],
                    defecto: None,
                    nombres_param: vec![],
                    cuerpo: Cuerpo::Nada, canon: None,
            kotlin: None,
                };
                if off != 0 {
                    m.cuerpo = match codigo(d, off as usize, s) {
                        Ok(c) => Cuerpo::Dex(Arc::new(c)),
                        Err(e) => Cuerpo::Malo(e),
                    };
                }
                let r = anotar_metodo(d, &mut m, an_met.get(&i).copied().unwrap_or(0), an_par.get(&i).copied().unwrap_or(0), s, &mut avisos);
                if let Err(e) = r {
                    avisos.push(format!("método {}: anotaciones ilegibles: {e}", m.nombre));
                }
                if let Some((_, v)) = defectos.iter().find(|x| x.0 == m.nombre && m.tipo.args.is_empty()) {
                    m.defecto = v.anotado(d).ok();
                }
                cl.metodos.push(m);
            }
        }
        s.gastar(l.p - ini)?;
    }
    // Valores iniciales de los campos estáticos.
    let mut vals = vec![];
    if c[7] != 0 {
        let mut l = Lector::en(&d.b, c[7] as usize);
        match lista(&mut l, d, 0) {
            Ok(Valor::Lista(v)) => vals = v,
            Ok(_) => {}
            Err(e) => avisos.push(format!("valores estáticos ilegibles: {e}")),
        }
        s.gastar(vals.len())?;
    }
    let estat = escritos(&cl, cl.metodo("<clinit>", "()V"), 0x67..=0x6d);
    for (k, i) in estaticos.into_iter().enumerate() {
        let f = &mut cl.campos[i];
        let nulo = |t: &Tipo| match t {
            Tipo::Long => Lit::Long(0),
            Tipo::Float => Lit::Float(0),
            Tipo::Double => Lit::Double(0),
            t if t.es_ref() => Lit::Nulo,
            _ => Lit::Int(0),
        };
        let v = vals.get(k).and_then(|v| v.literal(d)).unwrap_or_else(|| nulo(&f.desc));
        // Cero y `null` ya son el valor por defecto; solo hacen falta en los campos finales sin otra asignación.
        if v != nulo(&f.desc) || f.es(acc::FINAL) && !estat.contains(&f.nombre) {
            f.valor = Some(v);
        }
    }
    // DEX ordena los campos por nombre: se recupera el orden en que se inicializan, que en un enum es el de sus constantes.
    let inst = escritos(&cl, cl.metodos.iter().find(|m| &*m.nombre == "<init>"), 0x59..=0x5f);
    let orden: HashMap<Nom, usize> = estat.into_iter().chain(inst).enumerate().map(|(i, n)| (n, i + 1)).collect();
    cl.campos.sort_by_key(|f| (!f.es(acc::STATIC), orden.get(&f.nombre).copied().unwrap_or(0)));
    if cl.componentes.is_none() && cl.superc.as_deref() == Some("java/lang/Record") {
        cl.componentes = componentes_deducidos(&cl);
    }
    cl.avisos = avisos;
    Ok(cl)
}

/// Componentes de un registro sin su atributo: los da el constructor que rellena todos los campos en orden.
fn componentes_deducidos(c: &Clase) -> Option<Vec<Componente>> {
    let campos: Vec<&Campo> = c.campos.iter().filter(|f| !f.es(acc::STATIC)).collect();
    c.metodos.iter().filter(|m| &*m.nombre == "<init>" && m.tipo.args.len() == campos.len()).find_map(|m| {
        let Cuerpo::Dex(k) = &m.cuerpo else { return None };
        let ir = a_ir(k, m).ok()?;
        let mut de: HashMap<Reg, u32> = HashMap::new();
        let mut v: Vec<Option<Componente>> = vec![None; campos.len()];
        for i in ir.bloques.iter().flat_map(|b| &b.insts) {
            match &i.op {
                Op::Param(k) => {
                    de.insert(i.dst?, *k);
                }
                Op::CampoEsc(f, false) if f.clase == c.nombre.0 => {
                    let x = campos.iter().find(|x| x.nombre == f.nombre)?;
                    let k = *de.get(i.args.get(1)?)? as usize;
                    if m.tipo.args[k] != x.desc {
                        return None;
                    }
                    v[k] = Some(Componente { nombre: x.nombre.clone(), desc: x.desc.clone(), firma: x.firma.clone(), anots: vec![] });
                }
                _ => {}
            }
        }
        v.into_iter().collect()
    })
}

fn componentes(d: &Dex, v: &[(Nom, Valor)]) -> R<Vec<Componente>> {
    let nombres = campo_de(v, "componentNames").map(|v| v.textos(d)).unwrap_or_default();
    let Some(Valor::Lista(tipos)) = campo_de(v, "componentTypes") else { return Err("registro sin tipos".into()) };
    let firmas = match campo_de(v, "componentSignatures") {
        Some(Valor::Lista(f)) => f.clone(),
        _ => vec![],
    };
    if nombres.len() != tipos.len() {
        return Err("componentes de registro incoherentes".into());
    }
    let anots = match campo_de(v, "componentAnnotations") {
        Some(Valor::Lista(f)) => f.clone(),
        _ => vec![],
    };
    let mut r = vec![];
    for (i, (n, t)) in nombres.into_iter().zip(tipos).enumerate() {
        let Valor::Tipo(t) = t else { return Err("tipo de componente".into()) };
        let firma = match firmas.get(i) {
            Some(Valor::Anot(_, v)) => firma(d, v),
            _ => None,
        };
        let mut an = vec![];
        if let Some(Valor::Lista(v)) = anots.get(i) {
            for a in v {
                if let Valor::Anot(t, v) = a {
                    an.push(anot(d, *t, v)?);
                }
            }
        }
        r.push(Componente { nombre: n.ok_or("componente sin nombre")?, desc: d.tipo(*t)?, firma, anots: an });
    }
    Ok(r)
}

fn anotar_metodo(d: &Dex, m: &mut Metodo, off: u32, param: u32, s: &mut Saldo, avisos: &mut Vec<String>) -> R<()> {
    for (n, v) in separar(d, conjunto(d, off, s)?, &mut m.anots, avisos) {
        match &*n {
            "Signature" => m.firma = firma(d, &v),
            "Throws" => m.lanza = campo_de(&v, "value").map(|v| v.clases(d)).unwrap_or_default(),
            "MethodParameters" => {
                let nombres = campo_de(&v, "names").map(|v| v.textos(d)).unwrap_or_default();
                let Some(Valor::Lista(f)) = campo_de(&v, "accessFlags") else { continue };
                m.nombres_param = nombres.into_iter().zip(f).map(|(n, f)| (n, if let Valor::Ent(x, _) = f { *x as u32 } else { 0 })).collect();
            }
            _ => {}
        }
    }
    if param != 0 {
        let mut l = Lector::en(&d.b, param as usize);
        for _ in 0..l.l4()?.min(255) {
            let mut v = vec![];
            separar(d, conjunto(d, l.l4()?, s)?, &mut v, avisos);
            m.anots_param.push(v);
        }
    }
    Ok(())
}

fn codigo(d: &Arc<Dex>, off: usize, s: &mut Saldo) -> R<CodigoDex> {
    let mut l = Lector::en(&d.b, off);
    let (registros, entradas, _, intentos) = (l.l2()? as u32, l.l2()? as u32, l.l2()?, l.l2()? as u32);
    let (depuracion, tam) = (l.l4()?, l.l4()? as usize);
    let ini = l.p;
    if tam > l.resto() / 2 {
        return Err("código fuera del archivo".into());
    }
    s.gastar(2 * tam)?;
    if entradas > registros {
        return Err("registros de entrada incoherentes".into());
    }
    Ok(CodigoDex { dex: d.clone(), registros, entradas, ini, tam, intentos, depuracion })
}

/// Campos propios que asigna un inicializador, en el orden del código.
fn escritos(c: &Clase, m: Option<&Metodo>, ops: std::ops::RangeInclusive<u8>) -> Vec<Nom> {
    let mut r = vec![];
    let Some(Metodo { cuerpo: Cuerpo::Dex(k), .. }) = m else { return r };
    let mut vistos = HashSet::new();
    let code = k.unidades();
    let mut p = 0;
    while let Ok(i) = decodificar(&code, p) {
        if ops.contains(&i.op) {
            if let Ok(f) = k.dex.campo(i.idx) {
                if f.clase == c.nombre.0 && vistos.insert(f.nombre.clone()) {
                    r.push(f.nombre);
                }
            }
        }
        p += i.largo;
    }
    r
}

/// Reparte entre las clases la información de clases internas, que en DEX solo lleva cada una de sí misma.
pub fn enlazar(clases: &mut [Clase]) {
    let mut de: HashMap<Nom, Vec<Interna>> = HashMap::new();
    let mut propias: HashMap<Nom, Interna> = HashMap::new();
    for c in clases.iter().filter(|c| c.dex) {
        let Some(i) = c.info_interna() else { continue };
        if let Some(e) = i.externa.as_ref().or(c.encierra.as_ref().map(|e| &e.0)) {
            de.entry(e.clone()).or_default().push(i.clone());
        }
        propias.insert(c.nombre.0.clone(), i.clone());
    }
    let mut encierra: HashMap<Nom, Nom> = HashMap::new();
    for c in clases.iter() {
        if let Some(e) = c.encierra.as_ref().map(|e| e.0.clone()).or_else(|| c.info_interna().and_then(|i| i.externa.clone())) {
            encierra.insert(c.nombre.0.clone(), e);
        }
    }
    for c in clases.iter_mut().filter(|c| c.dex) {
        // Contenedoras, de fuera adentro, y después las propias.
        let mut n = c.nombre.0.clone();
        for _ in 0..32 {
            let Some(e) = encierra.get(&n) else { break };
            if let Some(i) = propias.get(e) {
                if !c.internas.iter().any(|x| x.nombre == i.nombre) {
                    c.internas.push(i.clone());
                }
            }
            n = e.clone();
        }
        for i in de.get(&c.nombre.0).into_iter().flatten() {
            if !c.internas.iter().any(|x| x.nombre == i.nombre) {
                c.internas.push(i.clone());
            }
        }
    }
}

// -------------------------------------------------------------- instrucciones

struct Ins {
    op: u8,
    largo: usize,
    a: u32,
    b: u32,
    c: u32,
    /// Literal o salto relativo.
    lit: i64,
    idx: u32,
    /// Segundo índice de `invoke-polymorphic`.
    idx2: u32,
    regs: Vec<u32>,
}

/// Formato de cada instrucción: `None` si no está definida.
fn formato(op: u8) -> Option<&'static str> {
    Some(match op {
        0x00 | 0x0e => "10x",
        0x01 | 0x04 | 0x07 | 0x21 | 0x7b..=0x8f | 0xb0..=0xcf => "12x",
        0x02 | 0x05 | 0x08 => "22x",
        0x03 | 0x06 | 0x09 => "32x",
        0x0a..=0x0d | 0x0f..=0x11 | 0x1d | 0x1e | 0x27 => "11x",
        0x12 => "11n",
        0x13 | 0x16 => "21s",
        0x14 | 0x17 => "31i",
        0x15 | 0x19 => "21h",
        0x18 => "51l",
        0x1a | 0x1c | 0x1f | 0x22 | 0x60..=0x6d | 0xfe | 0xff => "21c",
        0x1b => "31c",
        0x20 | 0x23 | 0x52..=0x5f => "22c",
        0x24 | 0x6e..=0x72 | 0xfc => "35c",
        0x25 | 0x74..=0x78 | 0xfd => "3rc",
        0x26 | 0x2b | 0x2c => "31t",
        0x28 => "10t",
        0x29 => "20t",
        0x2a => "30t",
        0x2d..=0x31 | 0x44..=0x51 | 0x90..=0xaf => "23x",
        0x32..=0x37 => "22t",
        0x38..=0x3d => "21t",
        0xd0..=0xd7 => "22s",
        0xd8..=0xe2 => "22b",
        0xfa => "45cc",
        0xfb => "4rcc",
        _ => return None,
    })
}

fn decodificar(c: &[u16], p: usize) -> R<Ins> {
    let u = |k: usize| c.get(p + k).map(|x| *x as u32).ok_or_else(|| "código truncado".to_string());
    let w = u(0)?;
    let op = w as u8;
    let mut i = Ins { op, largo: 1, a: 0, b: 0, c: 0, lit: 0, idx: 0, idx2: 0, regs: vec![] };
    // Datos de `switch` y de arreglos intercalados en el código.
    if op == 0 && w != 0 {
        let n = match w {
            0x0100 => 4 + 2 * u(1)? as usize,
            0x0200 => 2 + 4 * u(1)? as usize,
            0x0300 => 4 + ((u(2)? as usize | (u(3)? as usize) << 16).checked_mul(u(1)? as usize).ok_or("datos demasiado grandes")?).div_ceil(2),
            _ => return Err(format!("instrucción {w:#x} desconocida")),
        };
        if n > c.len() - p {
            return Err("datos fuera del método".into());
        }
        i.largo = n;
        i.idx = w;
        return Ok(i);
    }
    let f = formato(op).ok_or_else(|| format!("código de operación {op:#x} desconocido"))?;
    i.largo = (f.as_bytes()[0] - b'0') as usize;
    let u4 = |k: usize| -> R<u32> { Ok(u(k)? | u(k + 1)? << 16) };
    u(i.largo - 1)?;
    let (a8, a4, b4) = (w >> 8, w >> 8 & 0xf, w >> 12);
    match f {
        "10x" => {}
        "12x" => (i.a, i.b) = (a4, b4),
        "11n" => (i.a, i.lit) = (a4, ((b4 << 28) as i32 >> 28) as i64),
        "11x" => i.a = a8,
        "10t" => i.lit = a8 as u8 as i8 as i64,
        "20t" => i.lit = u(1)? as i16 as i64,
        "30t" => i.lit = u4(1)? as i32 as i64,
        "22x" => (i.a, i.b) = (a8, u(1)?),
        "32x" => (i.a, i.b) = (u(1)?, u(2)?),
        "21s" | "21t" => (i.a, i.lit) = (a8, u(1)? as i16 as i64),
        "21h" => i.a = a8,
        "21c" => (i.a, i.idx) = (a8, u(1)?),
        "31c" => (i.a, i.idx) = (a8, u4(1)?),
        "31i" | "31t" => (i.a, i.lit) = (a8, u4(1)? as i32 as i64),
        "51l" => (i.a, i.lit) = (a8, (u4(1)? as u64 | (u4(3)? as u64) << 32) as i64),
        "23x" => (i.a, i.b, i.c) = (a8, u(1)? & 0xff, u(1)? >> 8),
        "22b" => (i.a, i.b, i.lit) = (a8, u(1)? & 0xff, (u(1)? >> 8) as u8 as i8 as i64),
        "22t" | "22s" => (i.a, i.b, i.lit) = (a4, b4, u(1)? as i16 as i64),
        "22c" => (i.a, i.b, i.idx) = (a4, b4, u(1)?),
        "35c" | "45cc" => {
            let r = u(2)?;
            i.idx = u(1)?;
            let t = [r & 0xf, r >> 4 & 0xf, r >> 8 & 0xf, r >> 12, a4];
            i.regs = t.get(..b4 as usize).ok_or("demasiados argumentos")?.to_vec();
        }
        _ => {
            i.idx = u(1)?;
            let r = u(2)?;
            i.regs = (r..r + a8).collect();
        }
    }
    if f.starts_with('4') {
        i.idx2 = u(3)?;
    }
    if op == 0x15 {
        i.lit = ((u(1)? << 16) as i32) as i64;
    } else if op == 0x19 {
        i.lit = ((u(1)? as u64) << 48) as i64;
    }
    Ok(i)
}

/// ¿Puede lanzar? Coincide con `Inst::lanza` salvo en lo que nunca se observa.
fn lanza(op: u8) -> bool {
    matches!(op, 0x1c..=0x1f | 0x21..=0x27 | 0x44..=0x78 | 0x93 | 0x94 | 0x9e | 0x9f | 0xb3 | 0xb4 | 0xbe | 0xbf | 0xd3 | 0xd4 | 0xdb | 0xdc | 0xfa..=0xff)
}

impl CodigoDex {
    pub fn renombrar(&self, m: &Arc<Mapa>) {
        let _ = self.dex.mapa.set(m.clone());
    }
    /// Lo que nombran sus instrucciones; de un código ilegible, hasta donde se lee.
    pub fn citas(&self) -> Vec<crate::relaciones::Cita> {
        use crate::relaciones::Cita;
        let (c, d, mut v, mut p) = (self.unidades(), &self.dex, vec![], 0);
        while p < c.len() && let Ok(i) = decodificar(&c, p) {
            let x = match i.op {
                0x1a | 0x1b => d.textos.get(i.idx as usize).map(|t| Cita::Texto(String::from_utf16_lossy(&t.crudo))),
                0x1c | 0x1f | 0x20 | 0x22..=0x25 => d.tipo(i.idx).ok().map(Cita::Tipo),
                0x52..=0x6d => d.campo(i.idx).ok().map(|c| Cita::Campo { c, escribe: matches!(i.op, 0x59..=0x5f | 0x67..) }),
                0x6e..=0x72 | 0x74..=0x78 | 0xfa | 0xfb => d.metodo(i.idx, matches!(i.op, 0x72 | 0x78)).ok().map(|m| Cita::Llama { m, fija: matches!(i.op, 0x6f..=0x71 | 0x75..=0x77) }),
                0xfc | 0xfd => d.dinamica(i.idx).ok().map(Cita::Din),
                _ => None,
            };
            v.extend(x);
            p += i.largo.max(1);
        }
        v
    }
    fn unidades(&self) -> Vec<u16> {
        self.dex.b.get(self.ini..self.ini + 2 * self.tam).unwrap_or(&[]).chunks_exact(2).map(|b| u16::from_le_bytes([b[0], b[1]])).collect()
    }

    /// Tramos protegidos con sus cláusulas en orden: tipo (`None` = cualquiera) y manejador.
    fn protegidos(&self) -> R<Vec<(usize, usize, Vec<(Option<Nom>, usize)>)>> {
        let mut v = vec![];
        if self.intentos == 0 {
            return Ok(v);
        }
        let mut l = Lector::en(&self.dex.b, self.ini + 2 * (self.tam + (self.tam & 1)));
        let base = l.p + 8 * self.intentos as usize;
        for _ in 0..self.intentos {
            let (a, n, off) = (l.l4()? as usize, l.l2()? as usize, l.l2()? as usize);
            let mut h = Lector::en(&self.dex.b, base + off);
            let k = h.sleb()?;
            let mut c = vec![];
            for _ in 0..k.unsigned_abs().min(1000) {
                let (t, d) = (h.uleb()?, h.uleb()? as usize);
                c.push((Some(self.dex.nombre(t)?), d));
            }
            if k <= 0 {
                c.push((None, h.uleb()? as usize));
            }
            if a + n > self.tam || c.iter().any(|x| x.1 >= self.tam) {
                return Err("tabla de excepciones no válida".into());
            }
            v.push((a, a + n, c));
        }
        Ok(v)
    }

    /// Variables de la información de depuración.
    fn variables(&self, m: &Metodo) -> R<Vec<VarLocal>> {
        let mut r = vec![];
        if self.depuracion == 0 {
            return Ok(r);
        }
        let d = &self.dex;
        let mut l = Lector::en(&d.b, self.depuracion as usize);
        l.uleb()?;
        // (nombre, tipo, firma) de cada registro y dónde empezó.
        type Viva = (Nom, Tipo, Option<Tipo>, u32);
        let mut reg: BTreeMap<u32, (Viva, bool)> = BTreeMap::new();
        let mut k = self.registros - self.entradas;
        if !m.es(acc::STATIC) {
            k += 1;
        }
        let genericos = m.firma.as_deref().and_then(firma_metodo).filter(|f| f.args.len() == m.tipo.args.len());
        let n = l.uleb()? as usize;
        for i in 0..n.min(255) {
            let x = l.uleb()?;
            let Some(t) = m.tipo.args.get(i) else { continue };
            if x != 0 {
                reg.insert(k, ((d.texto(x - 1)?, t.clone(), genericos.as_ref().map(|f| f.args[i].clone()), 0), true));
            }
            k += if t.ancho() { 2 } else { 1 };
        }
        let mut pc = 0u32;
        let mut cerrar = |i: u32, v: &mut (Viva, bool), pc: u32| {
            if std::mem::replace(&mut v.1, false) && (v.0.3 < pc || v.0.3 == 0) {
                let (n, t, f, ini) = v.0.clone();
                r.push(VarLocal { ini, fin: pc, nombre: n, tipo: f.unwrap_or_else(|| t.clone()), desc: t, idx: i });
            }
        };
        loop {
            let op = l.u1()?;
            match op {
                0 => break,
                1 => pc = pc.saturating_add(l.uleb()?),
                2 => {
                    l.sleb()?;
                }
                3 | 4 => {
                    let (i, n, t) = (l.uleb()?, l.uleb()?, l.uleb()?);
                    let f = if op == 4 { l.uleb()? } else { 0 };
                    if let Some(v) = reg.get_mut(&i) {
                        cerrar(i, v, pc);
                    }
                    if n == 0 || t == 0 || i >= self.registros {
                        reg.remove(&i);
                        continue;
                    }
                    let f = if f == 0 { None } else { tipo_desc(&*d.texto(f - 1)?).map(|t| match d.mapa.get() { Some(m) => m.tipo(&t), None => t }) };
                    reg.insert(i, ((d.texto(n - 1)?, d.tipo(t - 1)?, f, pc), true));
                }
                5 => {
                    let i = l.uleb()?;
                    if let Some(v) = reg.get_mut(&i) {
                        cerrar(i, v, pc);
                    }
                }
                6 => {
                    let i = l.uleb()?;
                    if let Some(v) = reg.get_mut(&i) {
                        v.0.3 = pc;
                        v.1 = true;
                    }
                }
                7 | 8 => {}
                9 => {
                    l.uleb()?;
                }
                _ => pc = pc.saturating_add((op as u32 - 10) / 15),
            }
        }
        for (i, v) in &mut reg {
            cerrar(*i, v, self.tam as u32 + 1);
        }
        r.retain(|v| &*v.nombre != "this");
        Ok(r)
    }
}

/// Claves (tipo, manejador) en un orden que respeta la prioridad de todos los tramos.
fn ordenar(p: &[(usize, usize, Vec<(Option<Nom>, usize)>)]) -> Option<Vec<(Option<Nom>, usize)>> {
    let mut claves: Vec<(Option<Nom>, usize)> = vec![];
    let mut num: HashMap<(Option<Nom>, usize), usize> = HashMap::new();
    let mut sig: Vec<BTreeSet<usize>> = vec![];
    for (_, _, c) in p {
        let mut antes = None;
        for k in c {
            let i = *num.entry(k.clone()).or_insert_with(|| {
                claves.push(k.clone());
                sig.push(BTreeSet::new());
                claves.len() - 1
            });
            if let Some(a) = antes.filter(|a| *a != i) {
                sig[a as usize].insert(i);
            }
            antes = Some(i);
        }
    }
    let mut grado = vec![0; claves.len()];
    sig.iter().flatten().for_each(|x| grado[*x] += 1);
    let mut libres: BTreeSet<usize> = (0..claves.len()).filter(|i| grado[*i] == 0).collect();
    let mut o = vec![];
    while let Some(i) = libres.pop_first() {
        o.push(claves[i].clone());
        for &x in &sig[i] {
            grado[x] -= 1;
            if grado[x] == 0 {
                libres.insert(x);
            }
        }
    }
    (o.len() == claves.len()).then_some(o)
}

fn salto(p: usize, d: i64, n: usize) -> R<usize> {
    usize::try_from(p as i64 + d).ok().filter(|x| *x < n).ok_or_else(|| "salto fuera del método".into())
}

/// Casos de un `switch`: valor y destino.
fn casos(c: &[u16], p: usize, i: &Ins) -> R<Vec<(i32, usize)>> {
    let q = salto(p, i.lit, c.len())?;
    let u4 = |k: usize| c.get(k..k + 2).map(|x| (x[0] as u32 | (x[1] as u32) << 16) as i32).ok_or("switch truncado");
    let n = *c.get(q + 1).ok_or("switch truncado")? as usize;
    let empacado = i.op == 0x2b;
    if c[q] != if empacado { 0x100 } else { 0x200 } {
        return Err("datos de switch no válidos".into());
    }
    (0..n)
        .map(|k| {
            let (v, d) = if empacado { (u4(q + 2)?.wrapping_add(k as i32), u4(q + 4 + 2 * k)?) } else { (u4(q + 2 + 2 * k)?, u4(q + 2 + 2 * n + 2 * k)?) };
            Ok((v, salto(p, d as i64, c.len())?))
        })
        .collect()
}

/// Registros con un objeto creado por `new-instance` y aún sin construir, con la posición que lo creó.
type SinIni = BTreeMap<Reg, usize>;

struct Trad<'a> {
    c: &'a CodigoDex,
    m: &'a Metodo,
    code: Vec<u16>,
    insts: Vec<Inst>,
    ini: SinIni,
    sig: u32,
}

pub fn a_ir(c: &CodigoDex, m: &Metodo) -> Result<Ir, String> {
    let code = c.unidades();
    let n = code.len();
    if n == 0 || n > MAX_INSTS {
        return Err("código vacío o demasiado largo".into());
    }
    let prot = c.protegidos()?;
    let (filas, por_clave) = match ordenar(&prot) {
        Some(o) => (o, true),
        None => (prot.iter().flat_map(|p| p.2.iter().cloned()).collect(), false),
    };
    if filas.len() > 5000 {
        return Err("demasiados manejadores de excepción".into());
    }
    // Zonas de cada tramo.
    let mut cont = 0;
    let tramos: Vec<(usize, usize, Vec<usize>)> = prot
        .iter()
        .map(|(a, b, k)| {
            let mut z: Vec<usize> = k
                .iter()
                .map(|x| {
                    cont += 1;
                    if por_clave { filas.iter().position(|f| f == x).unwrap_or(0) } else { cont - 1 }
                })
                .collect();
            z.sort_unstable();
            z.dedup();
            (*a, *b, z)
        })
        .collect();
    let cubre = |p: usize| -> Vec<usize> { tramos.iter().find(|t| t.0 <= p && p < t.1).map(|t| t.2.clone()).unwrap_or_default() };
    // Código alcanzable y líderes de bloque.
    let mut lideres: BTreeSet<usize> = [0].into();
    let mut visto = vec![false; n];
    let mut pend = vec![0usize];
    pend.extend(filas.iter().map(|f| f.1));
    lideres.extend(filas.iter().map(|f| f.1));
    while let Some(mut p) = pend.pop() {
        loop {
            if p >= n {
                return Err("la ejecución sale del método".into());
            }
            if std::mem::replace(&mut visto[p], true) {
                break;
            }
            let i = decodificar(&code, p)?;
            let mut d = vec![];
            let mut sigue = true;
            match i.op {
                0 if i.largo > 1 => return Err("la ejecución entra en los datos".into()),
                0x28..=0x2a => {
                    d.push(salto(p, i.lit, n)?);
                    sigue = false;
                }
                0x32..=0x3d => d.push(salto(p, i.lit, n)?),
                // El tramo de un `synchronized` empieza justo después.
                0x1d => {
                    lideres.insert(p + i.largo);
                }
                0x2b | 0x2c => d.extend(casos(&code, p, &i)?.into_iter().map(|x| x.1)),
                0x0e..=0x11 | 0x27 => sigue = false,
                _ => {}
            }
            if !d.is_empty() || !sigue {
                lideres.insert(p + i.largo);
            }
            lideres.extend(&d);
            pend.extend(d);
            if !sigue {
                break;
            }
            p += i.largo;
        }
    }
    // Zonas de cada instrucción: lo que no lanza sigue en la zona de la anterior, para no trocear los bloques.
    let mut zonas_en: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    if !tramos.is_empty() {
        let (mut p, mut actual) = (0, vec![]);
        while p < n {
            if !visto[p] {
                p += 1;
                continue;
            }
            let i = decodificar(&code, p)?;
            let r = matches!(i.op, 0x0a..=0x0c);
            if lideres.contains(&p) && !r || lanza(i.op) {
                let z = cubre(p);
                if z != actual || lideres.contains(&p) {
                    lideres.insert(p);
                    actual = z;
                    zonas_en.insert(p, actual.clone());
                }
            }
            p += i.largo;
        }
    }
    let inicios: Vec<usize> = lideres.iter().copied().filter(|p| *p < n && visto[*p]).collect();
    let ids: HashMap<usize, usize> = inicios.iter().enumerate().map(|(k, p)| (*p, k + 1)).collect();
    let nreg = c.registros;
    let mut t = Trad { c, m, code, insts: vec![], ini: SinIni::new(), sig: nreg + 1 };
    let vars = c.variables(m).unwrap_or_default();
    let mut ir = Ir { nloc: nreg, ncanon: nreg + 1, vars, dex: true, ..Default::default() };
    // Entrada con los parámetros.
    let mut r = nreg - c.entradas;
    let mut ent = vec![];
    if !m.es(acc::STATIC) {
        ent.push(Inst { dst: Some(r), op: Op::Este, args: vec![], pos: 0 });
        r += 1;
    }
    for (i, a) in m.tipo.args.iter().enumerate() {
        ent.push(Inst { dst: Some(r), op: Op::Param(i as u32), args: vec![], pos: 0 });
        r += if a.ancho() { 2 } else { 1 };
    }
    if r > nreg {
        return Err("faltan registros para los parámetros".into());
    }
    ir.bloques.push(BloqueIr { insts: ent, term: Term::Ir(1), pos: 0, cubre: vec![] });
    // Objetos sin construir a la entrada de cada bloque: intersección de los caminos.
    let mut estados: Vec<Option<SinIni>> = vec![None; inicios.len()];
    estados[0] = Some(SinIni::new());
    let mut pend: Vec<usize> = vec![0];
    let mut manejadores: Vec<usize> = filas.iter().filter_map(|f| ids.get(&f.1)).map(|b| *b - 1).collect();
    let mut total = 0usize;
    let mut hechos: Vec<Option<(Vec<Inst>, Term)>> = vec![None; inicios.len()];
    loop {
        let Some(b) = pend.pop() else {
            // Manejadores a los que no llega ninguna excepción: también se traducen.
            let Some(h) = manejadores.pop() else { break };
            if estados[h].is_none() {
                estados[h] = Some(SinIni::new());
                pend.push(h);
            }
            continue;
        };
        t.ini = estados[b].clone().ok_or("estado perdido")?;
        t.insts = vec![];
        let term = t.bloque(inicios[b], &ids, &lideres, &mut total)?;
        // A un manejador llega lo que estaba sin construir durante todo el bloque.
        let comun = |a: &SinIni, b: &SinIni| -> SinIni { a.iter().filter(|(r, p)| b.get(r) == Some(p)).map(|(r, p)| (*r, *p)).collect() };
        let en_todo = comun(estados[b].as_ref().unwrap_or(&t.ini), &t.ini);
        let lanza = matches!(term, Term::Lanzar(_)) || t.insts.iter().any(|i| i.lanza());
        let hs: Vec<usize> = zonas_en.get(&inicios[b]).into_iter().flatten().filter(|_| lanza).filter_map(|z| ids.get(&filas[*z].1).copied()).collect();
        for (s, ini) in term.suc().into_iter().map(|s| (s, &t.ini)).chain(hs.into_iter().map(|h| (h, &en_todo))) {
            let e = &mut estados[s - 1];
            let nuevo = match e {
                None => ini.clone(),
                Some(x) => comun(x, ini),
            };
            if e.as_ref() != Some(&nuevo) {
                *e = Some(nuevo);
                pend.push(s - 1);
            }
        }
        hechos[b] = Some((std::mem::take(&mut t.insts), term));
    }
    for (b, h) in hechos.into_iter().enumerate() {
        let (insts, term) = h.unwrap_or((vec![], Term::Ret(None)));
        let cubre = zonas_en.get(&inicios[b]).cloned().unwrap_or_default();
        ir.bloques.push(BloqueIr { insts, term, pos: inicios[b] as u32, cubre });
    }
    // Aterrizaje de cada zona: guarda la excepción donde la busca `move-exception`.
    for (tipo, h) in filas {
        let d = *ids.get(&h).ok_or("manejador inalcanzable")?;
        let exc = t.nuevo();
        let cubre = ir.bloques[d].cubre.clone();
        ir.zonas.push(ZonaIr { tipos: tipo.into_iter().collect(), manejador: ir.bloques.len(), clase: ClaseZona::Captura });
        let i = |dst, op, args| Inst { dst: Some(dst), op, args, pos: h as u32 };
        ir.bloques.push(BloqueIr { insts: vec![i(exc, Op::Excepcion, vec![]), i(nreg, Op::Mover, vec![exc])], term: Term::Ir(d), pos: h as u32, cubre });
    }
    ir.nregs = t.sig;
    if por_clave {
        envolver(&mut ir);
    }
    rellenar_zonas(&mut ir);
    Ok(ir)
}

impl Trad<'_> {
    fn nuevo(&mut self) -> Reg {
        self.sig += 1;
        self.sig - 1
    }
    fn usar(&self, r: u32) -> R<Reg> {
        if r >= self.c.registros {
            return Err("registro fuera de rango".into());
        }
        if self.ini.contains_key(&r) {
            return Err("uso de un objeto sin construir".into());
        }
        Ok(r)
    }
    fn escribir(&mut self, r: u32) -> R<Reg> {
        if r >= self.c.registros {
            return Err("registro fuera de rango".into());
        }
        self.ini.remove(&r);
        Ok(r)
    }
    /// Emite una operación que lee `args` y escribe `dst`.
    fn emitir(&mut self, dst: Option<u32>, op: Op, args: &[u32], pos: usize) -> R<()> {
        let args = args.iter().map(|a| self.usar(*a)).collect::<R<_>>()?;
        let dst = dst.map(|d| self.escribir(d)).transpose()?;
        self.insts.push(Inst { dst, op, args, pos: pos as u32 });
        Ok(())
    }

    fn bloque(&mut self, ini: usize, ids: &HashMap<usize, usize>, lideres: &BTreeSet<usize>, total: &mut usize) -> R<Term> {
        let mut p = ini;
        let n = self.code.len();
        let id = |p: usize| ids.get(&p).copied().ok_or_else(|| "salto a mitad de una instrucción".to_string());
        loop {
            if p != ini && lideres.contains(&p) {
                return Ok(Term::Ir(id(p)?));
            }
            *total += 1;
            if *total > MAX_INSTS {
                return Err("método demasiado grande".into());
            }
            let i = decodificar(&self.code, p)?;
            let mut sig = p + i.largo;
            match i.op {
                0x0e => return Ok(Term::Ret(None)),
                0x0f..=0x11 => return Ok(Term::Ret(Some(self.usar(i.a)?))),
                0x27 => return Ok(Term::Lanzar(self.usar(i.a)?)),
                0x28..=0x2a => return Ok(Term::Ir(id(salto(p, i.lit, n)?)?)),
                0x2b | 0x2c => {
                    let d = id(sig)?;
                    let mut v = vec![];
                    for (k, x) in casos(&self.code, p, &i)? {
                        let b = id(x)?;
                        if b != d {
                            v.push((k, b));
                        }
                    }
                    return Ok(Term::Switch(self.usar(i.a)?, v, d));
                }
                0x32..=0x3d => {
                    const REL: [Rel; 6] = [Rel::Ig, Rel::No, Rel::Me, Rel::MaI, Rel::Ma, Rel::MeI];
                    let (si, no) = (id(salto(p, i.lit, n)?)?, id(sig)?);
                    let (a, b) = (self.usar(i.a)?, if i.op < 0x38 { Some(self.usar(i.b)?) } else { None });
                    return Ok(if si == no { Term::Ir(si) } else { Term::Si(REL[(i.op as usize - 0x32) % 6], a, b, si, no) });
                }
                _ => {}
            }
            // El resultado de una llamada lo recoge la instrucción siguiente.
            let mut res = None;
            if matches!(i.op, 0x24 | 0x25 | 0x6e..=0x72 | 0x74..=0x78 | 0xfa..=0xfd) {
                if let Ok(j) = decodificar(&self.code, sig) {
                    if matches!(j.op, 0x0a..=0x0c) {
                        res = Some(j.a);
                        sig += j.largo;
                    }
                }
            }
            self.instr(p, sig, &i, res)?;
            p = sig;
        }
    }

    /// Registros de los argumentos: los anchos ocupan dos.
    fn argumentos(&self, regs: &[u32], t: &[Tipo], recep: bool) -> R<Vec<u32>> {
        let mut v = vec![];
        let mut k = 0;
        if recep {
            v.push(*regs.first().ok_or("llamada sin receptor")?);
            k = 1;
        }
        for t in t {
            v.push(*regs.get(k).ok_or("faltan argumentos")?);
            k += if t.ancho() { 2 } else { 1 };
        }
        if k != regs.len() {
            return Err("argumentos de más".into());
        }
        Ok(v)
    }

    fn instr(&mut self, p: usize, sig: usize, i: &Ins, res: Option<u32>) -> R<()> {
        use Tipo::*;
        let d = self.c.dex.clone();
        let (a, b, c) = (i.a, i.b, i.c);
        match i.op {
            0 => {}
            0x01..=0x09 => {
                if let Some(x) = self.ini.get(&b).copied() {
                    self.escribir(a)?;
                    self.ini.insert(a, x);
                } else if a != b {
                    self.emitir(Some(a), Op::Mover, &[b], sig)?;
                }
            }
            0x0a..=0x0c => return Err("move-result sin llamada".into()),
            0x0d => {
                self.insts.push(Inst { dst: Some(a), op: Op::Mover, args: vec![self.c.registros], pos: sig as u32 });
                self.escribir(a)?;
            }
            0x12..=0x15 => self.emitir(Some(a), Op::ConstAmb(i.lit, false), &[], sig)?,
            0x16..=0x19 => self.emitir(Some(a), Op::ConstAmb(i.lit, true), &[], sig)?,
            0x1a | 0x1b => {
                let t = d.textos.get(i.idx as usize).ok_or("cadena inexistente")?;
                self.emitir(Some(a), Op::Const(Lit::Cadena(t.crudo.clone())), &[], sig)?
            }
            0x1c => self.emitir(Some(a), Op::Const(Lit::Clase(d.tipo(i.idx)?)), &[], sig)?,
            0x1d => self.emitir(None, Op::MonEnt, &[a], sig)?,
            0x1e => self.emitir(None, Op::MonSal, &[a], sig)?,
            0x1f => self.emitir(Some(a), Op::Cast(d.tipo(i.idx)?), &[a], sig)?,
            0x20 => self.emitir(Some(a), Op::Es(d.tipo(i.idx)?), &[b], sig)?,
            0x21 => self.emitir(Some(a), Op::Longitud, &[b], sig)?,
            0x22 => {
                self.escribir(a)?;
                self.ini.insert(a, p);
            }
            0x23 => {
                let t = d.tipo(i.idx)?;
                if t.elem().is_none() {
                    return Err("new-array sobre un tipo que no es arreglo".into());
                }
                self.emitir(Some(a), Op::NuevoArr(t), &[b], sig)?
            }
            0x24 | 0x25 => {
                let t = d.tipo(i.idx)?;
                if t.elem().is_none_or(|e| e.ancho()) {
                    return Err("filled-new-array no válido".into());
                }
                let v = i.regs.clone();
                match res {
                    Some(r) => self.emitir(Some(r), Op::ArrLit(t), &v, sig)?,
                    None => {
                        let args = v.iter().map(|r| self.usar(*r)).collect::<R<_>>()?;
                        let r = self.nuevo();
                        self.insts.push(Inst { dst: Some(r), op: Op::ArrLit(t), args, pos: sig as u32 });
                    }
                }
            }
            0x26 => {
                let q = salto(p, i.lit, self.code.len())?;
                let u = |k: usize| self.code.get(q + k).map(|x| *x as u64).ok_or("datos truncados");
                let (w, n) = (u(1)? as usize, (u(2)? | u(3)? << 16) as usize);
                if self.code[q] != 0x300 || !matches!(w, 1 | 2 | 4 | 8) || n * w > 2 * (self.code.len() - q) {
                    return Err("datos de arreglo no válidos".into());
                }
                let byte = |k: usize| u(4 + k / 2).map(|x| x >> (8 * (k % 2)) & 0xff);
                let mut v = Vec::with_capacity(n);
                for k in 0..n {
                    let mut x = 0u64;
                    for j in 0..w {
                        x |= byte(k * w + j)? << (8 * j);
                    }
                    v.push(match w {
                        1 => Lit::Int(x as i8 as i32),
                        2 => Lit::Int(x as i16 as i32),
                        4 => Lit::Int(x as i32),
                        _ => Lit::Long(x as i64),
                    });
                }
                self.emitir(None, Op::ArrDatos(Arc::new(v)), &[a], sig)?
            }
            0x2d..=0x31 => {
                let (t, n) = [(Float, -1), (Float, 1), (Double, -1), (Double, 1), (Long, 0)][i.op as usize - 0x2d].clone();
                self.emitir(Some(a), Op::Cmp(t, n), &[b, c], sig)?
            }
            0x44..=0x4a => self.emitir(Some(a), Op::ArrLee(elemento(i.op - 0x44)), &[b, c], sig)?,
            0x4b..=0x51 => self.emitir(None, Op::ArrEsc(elemento(i.op - 0x4b)), &[b, c, a], sig)?,
            0x52..=0x58 => self.emitir(Some(a), Op::CampoLee(Arc::new(d.campo(i.idx)?), false), &[b], sig)?,
            0x59..=0x5f => self.emitir(None, Op::CampoEsc(Arc::new(d.campo(i.idx)?), false), &[b, a], sig)?,
            0x60..=0x66 => self.emitir(Some(a), Op::CampoLee(Arc::new(d.campo(i.idx)?), true), &[], sig)?,
            0x67..=0x6d => self.emitir(None, Op::CampoEsc(Arc::new(d.campo(i.idx)?), true), &[a], sig)?,
            0x6e..=0x72 | 0x74..=0x78 => {
                let k = if i.op < 0x73 { i.op - 0x6e } else { i.op - 0x74 };
                self.llamada(k, d.metodo(i.idx, k == 4)?, i, res, sig)?
            }
            0xfa | 0xfb => {
                let mut m = d.metodo(i.idx, false)?;
                (m.desc, m.tipo) = d.proto(i.idx2)?;
                self.llamada(0, m, i, res, sig)?
            }
            0xfc | 0xfd => {
                let x = Arc::new(d.dinamica(i.idx)?);
                let t = metodo_desc(&x.desc).ok_or("descriptor de invoke-custom")?;
                let v = self.argumentos(&i.regs, &t.args, false)?;
                self.resultado(Op::Din(x), &t.ret, &v, res, sig)?
            }
            0xfe => self.emitir(Some(a), Op::ConstAsa(Constante::Asa(d.asa(i.idx)?)), &[], sig)?,
            0xff => self.emitir(Some(a), Op::ConstAsa(Constante::TipoMetodo(d.proto(i.idx)?.0)), &[], sig)?,
            0x7b | 0x7d | 0x7f | 0x80 => {
                let t = [Int, Int, Long, Long, Float, Double][i.op as usize - 0x7b].clone();
                self.emitir(Some(a), Op::Neg(t), &[b], sig)?
            }
            0x7c | 0x7e => {
                // `~x` es `x ^ -1`.
                let (t, l) = if i.op == 0x7c { (Int, Lit::Int(-1)) } else { (Long, Lit::Long(-1)) };
                self.con_literal(a, OpBin::Xor, t, b, l, false, sig)?
            }
            0x81..=0x8f => {
                let (x, y) = [
                    (Int, Long), (Int, Float), (Int, Double), (Long, Int), (Long, Float), (Long, Double), (Float, Int), (Float, Long), (Float, Double),
                    (Double, Int), (Double, Long), (Double, Float), (Int, Byte), (Int, Char), (Int, Short),
                ][i.op as usize - 0x81].clone();
                self.emitir(Some(a), Op::Conv(x, y), &[b], sig)?
            }
            0x90..=0xcf => {
                let (k, x, y) = if i.op < 0xb0 { (i.op - 0x90, b, c) } else { (i.op - 0xb0, a, b) };
                const O: [OpBin; 11] = [OpBin::Sum, OpBin::Res, OpBin::Mul, OpBin::Div, OpBin::Mod, OpBin::Y, OpBin::O, OpBin::Xor, OpBin::Shl, OpBin::Shr, OpBin::Ushr];
                let (t, o) = match k {
                    0..=10 => (Int, O[k as usize]),
                    11..=21 => (Long, O[k as usize - 11]),
                    22..=26 => (Float, O[k as usize - 22]),
                    _ => (Double, O[k as usize - 27]),
                };
                self.emitir(Some(a), Op::Bin(o, t), &[x, y], sig)?
            }
            0xd0..=0xe2 => {
                const O: [OpBin; 11] = [OpBin::Sum, OpBin::Res, OpBin::Mul, OpBin::Div, OpBin::Mod, OpBin::Y, OpBin::O, OpBin::Xor, OpBin::Shl, OpBin::Shr, OpBin::Ushr];
                let k = if i.op < 0xd8 { i.op - 0xd0 } else { i.op - 0xd8 } as usize;
                self.con_literal(a, O[k], Int, b, Lit::Int(i.lit as i32), k == 1, sig)?
            }
            _ => return Err(format!("código de operación {:#x} desconocido", i.op)),
        }
        Ok(())
    }

    /// Operación con un literal; `girada` si el literal es el primer operando.
    #[allow(clippy::too_many_arguments)]
    fn con_literal(&mut self, a: u32, o: OpBin, t: Tipo, b: u32, l: Lit, girada: bool, sig: usize) -> R<()> {
        let b = self.usar(b)?;
        let k = self.nuevo();
        self.insts.push(Inst { dst: Some(k), op: Op::Const(l), args: vec![], pos: sig as u32 });
        let dst = Some(self.escribir(a)?);
        self.insts.push(Inst { dst, op: Op::Bin(o, t), args: if girada { vec![k, b] } else { vec![b, k] }, pos: sig as u32 });
        Ok(())
    }

    fn resultado(&mut self, op: Op, ret: &Tipo, v: &[u32], res: Option<u32>, sig: usize) -> R<()> {
        if *ret == Tipo::Void {
            return if res.is_some() { Err("resultado de un método void".into()) } else { self.emitir(None, op, v, sig) };
        }
        if res.is_some() {
            return self.emitir(res, op, v, sig);
        }
        let args = v.iter().map(|r| self.usar(*r)).collect::<R<_>>()?;
        let r = self.nuevo();
        self.insts.push(Inst { dst: Some(r), op, args, pos: sig as u32 });
        Ok(())
    }

    /// `k`: 0 virtual, 1 super, 2 directa, 3 estática, 4 de interfaz.
    fn llamada(&mut self, k: u8, m: RefM, i: &Ins, res: Option<u32>, sig: usize) -> R<()> {
        let v = self.argumentos(&i.regs, &m.tipo.args, k != 3)?;
        if k == 2 && &*m.nombre == "<init>" {
            if let Some(sitio) = self.ini.get(&v[0]).copied() {
                let args = v[1..].iter().map(|r| self.usar(*r)).collect::<R<Vec<_>>>()?;
                let regs: Vec<u32> = self.ini.iter().filter(|x| *x.1 == sitio).map(|x| *x.0).collect();
                self.ini.retain(|_, x| *x != sitio);
                // Un solo registro recibe el objeto directamente.
                if let [r] = regs[..] {
                    self.insts.push(Inst { dst: Some(r), op: Op::NuevoObj(Arc::new(m)), args, pos: sig as u32 });
                } else {
                    let t = self.nuevo();
                    self.insts.push(Inst { dst: Some(t), op: Op::NuevoObj(Arc::new(m)), args, pos: sig as u32 });
                    for r in regs {
                        self.insts.push(Inst { dst: Some(r), op: Op::Mover, args: vec![t], pos: sig as u32 });
                    }
                }
                return Ok(());
            }
            if &*self.m.nombre != "<init>" {
                return Err("constructor sobre un objeto ya construido".into());
            }
        }
        let kl = match k {
            3 => KLl::Estatica,
            1 | 2 => KLl::Especial,
            _ => KLl::Virtual,
        };
        let ret = m.tipo.ret.clone();
        self.resultado(Op::Llamar(kl, Arc::new(m)), &ret, &v, res, sig)
    }
}

/// Elemento de `aget`/`aput`: el tipo de `int`/`float` y `long`/`double` lo decide el arreglo.
fn elemento(k: u8) -> Option<Tipo> {
    [None, None, None, Some(Tipo::Bool), Some(Tipo::Byte), Some(Tipo::Char), Some(Tipo::Short)][k as usize].clone()
}

// ------------------------------------------------------------------- zonas

/// Tras un `catch` de cualquier excepción, Dalvik no menciona los `try` exteriores porque no pueden actuar.
/// Se añaden detrás de él (sin efecto) los que también cubren su manejador, para recuperar el anidamiento.
fn envolver(ir: &mut Ir) {
    let nz = ir.zonas.len();
    if nz < 2 || nz > 1000 || nz.saturating_mul(ir.bloques.len()) > 5_000_000 {
        return;
    }
    let g = crate::grafo::Grafo::nuevo((0..ir.bloques.len()).map(|b| ir.suc(b)).collect());
    let mut sig: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nz];
    for b in &ir.bloques {
        b.cubre.windows(2).for_each(|w| {
            sig[w[0]].insert(w[1]);
        });
    }
    let mut cubre: Vec<BTreeSet<usize>> = ir.bloques.iter().map(|b| b.cubre.iter().copied().collect()).collect();
    for _ in 0..16 {
        let mut cambio = false;
        for z in (0..nz).filter(|z| ir.zonas[*z].tipos.is_empty()) {
            let l = ir.zonas[z].manejador;
            // Zonas de lo primero que puede lanzar el manejador.
            let mut b = l;
            for _ in 0..32 {
                match ir.bloques[b].term {
                    Term::Ir(x) if !ir.bloques[b].lanza() => b = x,
                    _ => break,
                }
            }
            let fuera: Vec<usize> = cubre[b]
                .iter()
                .copied()
                .filter(|y| *y != z && cubre.iter().enumerate().any(|(i, c)| c.contains(y) && ir.bloques[i].lanza() && g.num[i] != usize::MAX && !g.domina(l, i)))
                .collect();
            for c in cubre.iter_mut().filter(|c| c.contains(&z)) {
                for y in &fuera {
                    if c.insert(*y) {
                        cambio = true;
                        sig[z].insert(*y);
                    }
                }
            }
        }
        if !cambio {
            break;
        }
    }
    let mut grado = vec![0; nz];
    sig.iter().flatten().for_each(|x| grado[*x] += 1);
    let mut libres: BTreeSet<usize> = (0..nz).filter(|i| grado[*i] == 0).collect();
    let mut puesto = vec![usize::MAX; nz];
    let mut orden = vec![];
    while let Some(i) = libres.pop_first() {
        puesto[i] = orden.len();
        orden.push(ir.zonas[i].clone());
        for &x in &sig[i] {
            grado[x] -= 1;
            if grado[x] == 0 {
                libres.insert(x);
            }
        }
    }
    // Si las prioridades se contradicen, se deja como estaba.
    if orden.len() < nz {
        return;
    }
    ir.zonas = orden;
    for (b, c) in ir.bloques.iter_mut().zip(cubre) {
        b.cubre = c.into_iter().map(|z| puesto[z]).collect();
        b.cubre.sort_unstable();
    }
}

/// D8 solo protege las instrucciones que lanzan. Los bloques intermedios que no lanzan se añaden a la zona:
/// el comportamiento es el mismo y el tramo vuelve a ser el del `try` o `synchronized` original.
fn rellenar_zonas(ir: &mut Ir) {
    let n = ir.bloques.len();
    if ir.zonas.is_empty() || n.saturating_mul(ir.zonas.len()) > 20_000_000 {
        return;
    }
    let normales: Vec<Vec<usize>> = ir.bloques.iter().map(|b| b.term.suc()).collect();
    let mut pred = vec![vec![]; n];
    for (b, s) in normales.iter().enumerate() {
        s.iter().for_each(|x| pred[*x].push(b));
    }
    let libre: Vec<bool> = ir.bloques.iter().enumerate().map(|(i, b)| i != 0 && !b.lanza()).collect();
    let aterriza: HashSet<usize> = ir.zonas.iter().map(|z| z.manejador).collect();
    let mut cub: Vec<Vec<bool>> = vec![vec![false; n]; ir.zonas.len()];
    for (i, b) in ir.bloques.iter().enumerate() {
        b.cubre.iter().for_each(|z| cub[*z][i] = true);
    }
    let alcanza = |ini: Vec<usize>, vec: &[Vec<usize>], pasa: &dyn Fn(usize) -> bool| {
        let mut v = vec![false; n];
        let mut p = ini;
        while let Some(b) = p.pop() {
            for &s in &vec[b] {
                if !v[s] && pasa(s) {
                    v[s] = true;
                    p.push(s);
                }
            }
        }
        v
    };
    for z in 0..ir.zonas.len() {
        let dentro: Vec<usize> = (0..n).filter(|b| cub[z][*b]).collect();
        if dentro.is_empty() {
            continue;
        }
        let h = ir.zonas[z].manejador;
        // Lo que se alcanza desde el manejador sin volver a entrar queda fuera.
        let del_manejador = alcanza(vec![h], &normales, &|b| !cub[z][b]);
        let ok = |b: usize| libre[b] && !cub[z][b] && !del_manejador[b] && !aterriza.contains(&b);
        let mut nuevos: Vec<bool>;
        let monitor = normales[h].first().is_some_and(|b| ir.bloques[*b].insts.iter().any(|i| i.op == Op::MonSal) || normales[*b].first().is_some_and(|b| ir.bloques[*b].insts.first().is_some_and(|i| i.op == Op::MonSal)));
        if monitor {
            // Todo lo que lleva sin remedio al código protegido, hasta el `monitor-enter`.
            nuevos = (0..n).map(ok).collect();
            loop {
                let quitar: Vec<usize> = (0..n).filter(|b| nuevos[*b] && normales[*b].iter().any(|s| !nuevos[*s] && !cub[z][*s]) || nuevos[*b] && normales[*b].is_empty()).collect();
                if quitar.is_empty() {
                    break;
                }
                quitar.into_iter().for_each(|b| nuevos[b] = false);
            }
        } else {
            let (a, b) = (alcanza(dentro.clone(), &normales, &ok), alcanza(dentro.clone(), &pred, &ok));
            nuevos = a.iter().zip(&b).map(|(a, b)| *a && *b).collect();
        }
        if !nuevos.iter().any(|x| *x) {
            continue;
        }
        // También en las zonas que contienen a esta.
        for y in 0..ir.zonas.len() {
            if y != z && !dentro.iter().all(|b| cub[y][*b]) {
                continue;
            }
            for b in (0..n).filter(|b| nuevos[*b]) {
                if !std::mem::replace(&mut cub[y][b], true) {
                    let c = &mut ir.bloques[b].cubre;
                    c.push(y);
                    c.sort_unstable();
                }
            }
        }
    }
}

// ----------------------------------------------------------------- lambdas

#[derive(Clone, Debug, PartialEq)]
enum Fuente {
    Este,
    Param(u32),
    Campo(Nom),
    Resultado,
}

/// Valor seguido por un puente: de dónde sale y a qué tipo se convirtió.
#[derive(Clone, Debug)]
struct Dato {
    f: Fuente,
    tipo: Option<Tipo>,
    /// Última conversión de caja aplicada, por si resulta ser el propio destino.
    via: Option<(u8, Arc<RefM>)>,
}

/// Método al que solo reenvía `m`, con su clase de asa, sus argumentos y el tipo del resultado.
struct Puente {
    clase: u8,
    metodo: Arc<RefM>,
    args: Vec<Dato>,
    ret: Option<Tipo>,
}

fn es_caja(m: &RefM) -> Option<bool> {
    let n = m.clase.nombre_clase()?;
    let p = Tipo::clase(n).desencajar()?;
    if &*m.nombre == "valueOf" && m.tipo.args == [p.clone()] {
        return Some(true);
    }
    (m.tipo.args.is_empty() && m.tipo.ret == p && m.nombre.ends_with("Value")).then_some(false)
}

fn puente(m: &Metodo) -> Option<Puente> {
    let Cuerpo::Dex(c) = &m.cuerpo else { return None };
    if c.tam > 400 || c.intentos != 0 {
        return None;
    }
    let ir = a_ir(c, m).ok()?;
    let mut regs: HashMap<Reg, Dato> = HashMap::new();
    let mut dest: Option<Puente> = None;
    let mut b = 0;
    for _ in 0..8 {
        for i in &ir.bloques[b].insts {
            let a = |k: usize| i.args.get(k).and_then(|r| regs.get(r)).cloned();
            let simple = |f| Dato { f, tipo: None, via: None };
            let d = match &i.op {
                Op::Este => simple(Fuente::Este),
                Op::Param(k) => simple(Fuente::Param(*k)),
                Op::Mover => a(0)?,
                Op::CampoLee(f, false) if a(0)?.f == Fuente::Este => simple(Fuente::Campo(f.nombre.clone())),
                Op::Cast(t) => {
                    let mut x = a(0)?;
                    if x.f == Fuente::Resultado || x.tipo.is_some() {
                        return None;
                    }
                    x.tipo = Some(t.clone());
                    x
                }
                Op::Llamar(..) | Op::NuevoObj(_) => {
                    let (k, m) = match &i.op {
                        Op::Llamar(KLl::Estatica, m) => (6, m),
                        Op::Llamar(KLl::Especial, m) => (7, m),
                        Op::Llamar(KLl::Virtual, m) => (if m.interfaz { 9 } else { 5 }, m),
                        Op::NuevoObj(m) => (8, m),
                        _ => return None,
                    };
                    let v: Vec<Dato> = i.args.iter().map(|r| regs.get(r).cloned()).collect::<Option<_>>()?;
                    match (es_caja(m), &v[..]) {
                        (Some(encajar), [x]) if x.via.is_none() => {
                            let mut x = x.clone();
                            x.via = Some((k, m.clone()));
                            if x.f == Fuente::Resultado {
                                dest.as_mut()?.ret = Some(if encajar { m.clase.clone() } else { m.tipo.ret.clone() });
                            } else if !encajar && x.tipo.is_none() {
                                x.tipo = Some(m.clase.clone());
                            }
                            x
                        }
                        _ => {
                            if dest.is_some() || v.iter().any(|x| x.f == Fuente::Resultado) {
                                return None;
                            }
                            dest = Some(Puente { clase: k, metodo: m.clone(), args: v, ret: None });
                            simple(Fuente::Resultado)
                        }
                    }
                }
                _ => return None,
            };
            if let Some(r) = i.dst {
                regs.insert(r, d);
            }
        }
        match &ir.bloques[b].term {
            Term::Ir(x) => b = *x,
            Term::Ret(None) => return dest,
            Term::Ret(Some(r)) => {
                let x = regs.get(r)?;
                return match (x.f == Fuente::Resultado, &x.via) {
                    (true, _) => dest,
                    // `Integer::intValue` y similares: la conversión era el destino.
                    (false, Some((k, m))) if dest.is_none() => Some(Puente { clase: *k, metodo: m.clone(), args: vec![Dato { via: None, ..x.clone() }], ret: None }),
                    _ => None,
                };
            }
            _ => return None,
        }
    }
    None
}

/// Lo recuperado de las clases lambda de D8.
#[derive(Default)]
pub struct Lambdas {
    /// `invokedynamic` equivalente a crear cada clase.
    pub din: HashMap<Nom, Arc<Dinamica>>,
    /// Métodos de acceso que solo usaban esas clases.
    pub accesos: HashSet<(Nom, Nom, Nom)>,
}

pub fn lambdas(clases: &HashMap<Nom, &Clase>) -> Lambdas {
    use rayon::prelude::*;
    let v: Vec<_> = clases.par_iter().filter(|(_, c)| c.dex && c.es(acc::SYNTHETIC)).map(|(n, c)| (n.clone(), *c, lambda(c, clases))).collect();
    let mut r = Lambdas::default();
    let mut siguen = vec![];
    for (n, c, l) in v {
        match l {
            Some((d, a)) => {
                r.din.insert(n, Arc::new(d));
                r.accesos.extend(a);
            }
            None => siguen.extend(c.metodos.iter().filter_map(puente)),
        }
    }
    for p in siguen {
        if let Some(n) = p.metodo.clase.nombre_clase() {
            r.accesos.remove(&(n.clone(), p.metodo.nombre.clone(), p.metodo.desc.clone()));
        }
    }
    r
}

fn lambda(c: &Clase, clases: &HashMap<Nom, &Clase>) -> Option<(Dinamica, Vec<(Nom, Nom, Nom)>)> {
    let mut accesos = vec![];
    if !c.superc.as_deref().is_some_and(|s| s == "java/lang/Object") || c.interfaces.is_empty() {
        return None;
    }
    let propio = |m: &&Metodo| !m.es(acc::BRIDGE) && !m.nombre.starts_with('<');
    let mut ms = c.metodos.iter().filter(propio);
    let (m, None) = (ms.next()?, ms.next()) else { return None };
    let mut ctores = c.metodos.iter().filter(|m| &*m.nombre == "<init>");
    let (ctor, None) = (ctores.next()?, ctores.next()) else { return None };
    // El constructor solo guarda cada parámetro en su campo.
    let Cuerpo::Dex(k) = &ctor.cuerpo else { return None };
    let ir = a_ir(k, ctor).ok()?;
    let mut campo_de: Vec<Option<Nom>> = vec![None; ctor.tipo.args.len()];
    let mut regs: HashMap<Reg, u32> = HashMap::new();
    for i in ir.bloques.iter().flat_map(|b| &b.insts) {
        match &i.op {
            Op::Este => {}
            Op::Param(k) => {
                regs.insert(i.dst?, *k);
            }
            Op::CampoEsc(f, false) => *campo_de.get_mut(*regs.get(i.args.get(1)?)? as usize)? = Some(f.nombre.clone()),
            Op::Llamar(KLl::Especial, m) if &*m.nombre == "<init>" && m.tipo.args.is_empty() => {}
            _ => return None,
        }
    }
    let p = puente(m)?;
    let nc = campo_de.len();
    if c.campos.iter().filter(|f| !f.es(acc::STATIC)).count() != nc || p.args.len() != nc + m.tipo.args.len() {
        return None;
    }
    let mut inst = m.tipo.clone();
    for (i, a) in p.args.iter().enumerate() {
        match (&a.f, campo_de.get(i)) {
            (Fuente::Campo(n), Some(Some(k))) if n == k => {}
            (Fuente::Param(k), None) if *k as usize == i - nc => {
                if let Some(t) = &a.tipo {
                    inst.args[i - nc] = t.clone();
                }
            }
            _ => return None,
        }
    }
    let (mut k, mut dest) = (p.clase, p.metodo);
    if inst.ret.es_ref() {
        let r = if k == 8 { dest.clase.clone() } else { dest.tipo.ret.clone() };
        if let Some(t) = p.ret.or(Some(r)).filter(|t| t.es_ref()) {
            inst.ret = t;
        }
    }
    // Métodos de acceso que solo reenvían.
    for _ in 0..4 {
        let Some(x) = dest.clase.nombre_clase().and_then(|n| clases.get(n)).and_then(|c| c.metodo(&dest.nombre, &dest.desc)) else { break };
        if k != 6 || !x.es(acc::SYNTHETIC) || !(x.nombre.starts_with("$r8$lambda$") || x.nombre.starts_with("-$$Nest$")) {
            break;
        }
        let Some(q) = puente(x) else { break };
        if q.args.len() != x.tipo.args.len() || q.ret.is_some() || q.args.iter().enumerate().any(|(i, a)| a.f != Fuente::Param(i as u32) || a.tipo.is_some() || a.via.is_some()) {
            break;
        }
        accesos.push((dest.clase.nombre_clase()?.clone(), dest.nombre.clone(), dest.desc.clone()));
        (k, dest) = (q.clase, q.metodo);
    }
    let mut desc = String::from("(");
    ctor.tipo.args.iter().for_each(|t| a_desc(t, &mut desc));
    desc.push_str(&format!(")L{};", c.interfaces[0]));
    let mut di = String::from("(");
    inst.args.iter().for_each(|t| a_desc(t, &mut di));
    di.push(')');
    a_desc(&inst.ret, &mut di);
    let mut args = vec![Constante::TipoMetodo(m.desc.clone()), Constante::Asa(Asa::Metodo(k, dest)), Constante::TipoMetodo(di.into())];
    let varias = c.interfaces.len() > 1;
    if varias {
        args.extend([Constante::Lit(Lit::Int(2)), Constante::Lit(Lit::Int(c.interfaces.len() as i32 - 1))]);
        args.extend(c.interfaces[1..].iter().map(|n| Constante::Lit(Lit::Clase(Tipo::clase(n)))));
    }
    let fabrica = RefM {
        clase: Tipo::clase("java/lang/invoke/LambdaMetafactory"),
        nombre: if varias { "altMetafactory" } else { "metafactory" }.into(),
        desc: "()V".into(),
        tipo: DescM { args: vec![], ret: Tipo::Void },
        interfaz: false,
    };
    Some((Dinamica { nombre: m.nombre.clone(), desc: desc.into(), arranque: Asa::Metodo(6, Arc::new(fabrica)), args }, accesos))
}

/// Sustituye la creación de clases lambda por el `invokedynamic` original.
pub fn restaurar_lambdas(ir: &mut Ir, t: &HashMap<Nom, Arc<Dinamica>>) {
    if t.is_empty() {
        return;
    }
    for i in ir.bloques.iter_mut().flat_map(|b| &mut b.insts) {
        let d = match &i.op {
            Op::NuevoObj(m) => m.clase.nombre_clase().and_then(|n| t.get(n)),
            Op::CampoLee(f, true) if f.tipo.es_clase(&f.clase) => t.get(&f.clase).filter(|d| d.desc.starts_with("()")),
            _ => None,
        };
        if let Some(d) = d {
            i.op = Op::Din(d.clone());
        }
    }
}

// -------------------------------------------------------------- desensamblado

/// Desensamblado legible, para los métodos que no se pueden recuperar.
pub fn desensamblar(c: &CodigoDex) -> Vec<String> {
    let code = c.unidades();
    let d = &c.dex;
    let mut v = vec![];
    let mut p = 0;
    while p < code.len() && v.len() < 20_000 {
        let i = match decodificar(&code, p) {
            Ok(i) => i,
            Err(e) => {
                v.push(format!("{p:04x}: {e}"));
                break;
            }
        };
        if i.op == 0 && i.largo > 1 {
            v.push(format!("{p:04x}: datos ({} unidades)", i.largo));
            p += i.largo;
            continue;
        }
        let met = |i: u32| d.metodo(i, false).map(|m| format!("{}.{}{}", texto_tipo(&m.clase), m.nombre, m.desc)).unwrap_or_else(|e| e);
        let tipo = |i: u32| d.tipo(i).map(|t| texto_tipo(&t)).unwrap_or_else(|e| e);
        let regs = || format!("{{{}}}", i.regs.iter().map(|r| format!("v{r}")).collect::<Vec<_>>().join(", "));
        let dest = |l: i64| format!("{:04x}", p as i64 + l);
        let det = match formato(i.op).unwrap_or("10x") {
            "10x" => String::new(),
            "12x" | "22x" | "32x" => format!(" v{}, v{}", i.a, i.b),
            "11x" => format!(" v{}", i.a),
            "11n" | "21s" | "31i" | "21h" | "51l" => format!(" v{}, {}", i.a, i.lit),
            "10t" | "20t" | "30t" => format!(" {}", dest(i.lit)),
            "21t" => format!(" v{}, {}", i.a, dest(i.lit)),
            "22t" => format!(" v{}, v{}, {}", i.a, i.b, dest(i.lit)),
            "31t" if i.op != 0x26 => {
                format!(" v{}, [{}]", i.a, casos(&code, p, &i).unwrap_or_default().iter().map(|(k, x)| format!("{k}: {x:04x}")).collect::<Vec<_>>().join(", "))
            }
            "31t" => format!(" v{}, {}", i.a, dest(i.lit)),
            "23x" => format!(" v{}, v{}, v{}", i.a, i.b, i.c),
            "22b" | "22s" => format!(" v{}, v{}, {}", i.a, i.b, i.lit),
            "21c" | "31c" | "22c" => {
                let x = match i.op {
                    0x1a | 0x1b => d.texto(i.idx).map(|t| format!("{t:?}")).unwrap_or_else(|e| e),
                    0x1c | 0x1f | 0x20 | 0x22 | 0x23 => tipo(i.idx),
                    0x52..=0x6d => d.campo(i.idx).map(|f| format!("{}.{}", f.clase, f.nombre)).unwrap_or_else(|e| e),
                    0xff => d.proto(i.idx).map(|p| p.0.to_string()).unwrap_or_else(|e| e),
                    _ => format!("asa@{}", i.idx),
                };
                if matches!(i.op, 0x20 | 0x23 | 0x52..=0x5f) { format!(" v{}, v{}, {x}", i.a, i.b) } else { format!(" v{}, {x}", i.a) }
            }
            _ => match i.op {
                0x24 | 0x25 => format!(" {}, {}", regs(), tipo(i.idx)),
                0xfc | 0xfd => format!(" {}, {}", regs(), d.dinamica(i.idx).map(|x| format!("{}{}", x.nombre, x.desc)).unwrap_or_else(|e| e)),
                _ => format!(" {}, {}", regs(), met(i.idx)),
            },
        };
        v.push(format!("{p:04x}: {}{det}", mnemonico(i.op)));
        p += i.largo;
    }
    for (a, b, k) in c.protegidos().unwrap_or_default() {
        for (t, h) in k {
            v.push(format!("excepción [{a:04x}, {b:04x}) -> {h:04x}: {}", t.as_deref().unwrap_or("cualquiera")));
        }
    }
    v
}

fn texto_tipo(t: &Tipo) -> String {
    let mut o = String::new();
    a_desc(t, &mut o);
    o
}

fn mnemonico(op: u8) -> String {
    const BASE: [&str; 0x44] = [
        "nop", "move", "move/from16", "move/16", "move-wide", "move-wide/from16", "move-wide/16", "move-object", "move-object/from16", "move-object/16",
        "move-result", "move-result-wide", "move-result-object", "move-exception", "return-void", "return", "return-wide", "return-object", "const/4",
        "const/16", "const", "const/high16", "const-wide/16", "const-wide/32", "const-wide", "const-wide/high16", "const-string", "const-string/jumbo",
        "const-class", "monitor-enter", "monitor-exit", "check-cast", "instance-of", "array-length", "new-instance", "new-array", "filled-new-array",
        "filled-new-array/range", "fill-array-data", "throw", "goto", "goto/16", "goto/32", "packed-switch", "sparse-switch", "cmpl-float", "cmpg-float",
        "cmpl-double", "cmpg-double", "cmp-long", "if-eq", "if-ne", "if-lt", "if-ge", "if-gt", "if-le", "if-eqz", "if-nez", "if-ltz", "if-gez", "if-gtz",
        "if-lez", "?", "?", "?", "?", "?", "?",
    ];
    const SUF: [&str; 7] = ["", "-wide", "-object", "-boolean", "-byte", "-char", "-short"];
    const INV: [&str; 5] = ["virtual", "super", "direct", "static", "interface"];
    const CONV: [&str; 21] = [
        "neg-int", "not-int", "neg-long", "not-long", "neg-float", "neg-double", "int-to-long", "int-to-float", "int-to-double", "long-to-int", "long-to-float",
        "long-to-double", "float-to-int", "float-to-long", "float-to-double", "double-to-int", "double-to-long", "double-to-float", "int-to-byte", "int-to-char",
        "int-to-short",
    ];
    const ARIT: [&str; 11] = ["add", "sub", "mul", "div", "rem", "and", "or", "xor", "shl", "shr", "ushr"];
    let bin = |k: usize| match k {
        0..=10 => format!("{}-int", ARIT[k]),
        11..=21 => format!("{}-long", ARIT[k - 11]),
        22..=26 => format!("{}-float", ARIT[k - 22]),
        _ => format!("{}-double", ARIT[(k - 27).min(4)]),
    };
    let k = op as usize;
    match op {
        0..=0x43 => BASE[k].into(),
        0x44..=0x4a => format!("aget{}", SUF[k - 0x44]),
        0x4b..=0x51 => format!("aput{}", SUF[k - 0x4b]),
        0x52..=0x58 => format!("iget{}", SUF[k - 0x52]),
        0x59..=0x5f => format!("iput{}", SUF[k - 0x59]),
        0x60..=0x66 => format!("sget{}", SUF[k - 0x60]),
        0x67..=0x6d => format!("sput{}", SUF[k - 0x67]),
        0x6e..=0x72 => format!("invoke-{}", INV[k - 0x6e]),
        0x74..=0x78 => format!("invoke-{}/range", INV[k - 0x74]),
        0x7b..=0x8f => CONV[k - 0x7b].into(),
        0x90..=0xaf => bin(k - 0x90),
        0xb0..=0xcf => format!("{}/2addr", bin(k - 0xb0)),
        0xd0..=0xd7 => if k == 0xd1 { "rsub-int".into() } else { format!("{}-int/lit16", ARIT[k - 0xd0]) },
        0xd8..=0xe2 => if k == 0xd9 { "rsub-int/lit8".into() } else { format!("{}-int/lit8", ARIT[k - 0xd8]) },
        0xfa => "invoke-polymorphic".into(),
        0xfb => "invoke-polymorphic/range".into(),
        0xfc => "invoke-custom".into(),
        0xfd => "invoke-custom/range".into(),
        0xfe => "const-method-handle".into(),
        0xff => "const-method-type".into(),
        _ => format!("op-{op:02x}"),
    }
}
