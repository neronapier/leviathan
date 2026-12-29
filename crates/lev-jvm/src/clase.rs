//! Lector del formato `.class`.
use crate::lector::*;
use crate::modelo::*;
use crate::tipos::*;
use crate::renombrar::Mapa;
use std::sync::{Arc, OnceLock};

#[derive(Clone, Debug)]
enum Cp {
    Nada,
    Utf(Arc<[u8]>),
    Int(i32),
    Float(u32),
    Long(i64),
    Double(u64),
    Clase(u16),
    Cadena(u16),
    Ref(u8, u16, u16),
    NomTipo(u16, u16),
    Asa(u8, u16),
    TipoMetodo(u16),
    Din(u16, u16),
    Modulo(u16),
}

#[derive(Debug, Default)]
pub struct Constantes {
    cp: Vec<Cp>,
    textos: Vec<Option<Nom>>,
    arranques: Vec<(u16, Vec<u16>)>,
    /// Nombres nuevos para lo que citan las instrucciones; se pone cuando ya está todo leído.
    mapa: OnceLock<Arc<Mapa>>,
}

#[derive(Clone, Debug)]
pub struct VarLocal {
    pub ini: u32,
    pub fin: u32,
    pub nombre: Nom,
    /// Tipo genérico si se conoce.
    pub tipo: Tipo,
    /// Tipo borrado.
    pub desc: Tipo,
    pub idx: u32,
}

#[derive(Debug)]
pub struct CodigoJvm {
    pub cons: Arc<Constantes>,
    pub codigo: Vec<u8>,
    pub max_pila: u32,
    pub max_loc: u32,
    pub tabla: Vec<(u32, u32, u32, Option<Nom>)>,
    pub vars: Vec<VarLocal>,
}

impl Constantes {
    fn leer(l: &mut Lector) -> R<Self> {
        let n = l.u2()? as usize;
        let mut cp = Vec::with_capacity(n.min(l.resto()));
        cp.push(Cp::Nada);
        while cp.len() < n {
            let t = l.u1()?;
            let mut doble = false;
            cp.push(match t {
                1 => {
                    let n = l.u2()? as usize;
                    Cp::Utf(l.bytes(n)?.into())
                }
                3 => Cp::Int(l.u4()? as i32),
                4 => Cp::Float(l.u4()?),
                5 | 6 => {
                    doble = true;
                    let v = (l.u4()? as u64) << 32 | l.u4()? as u64;
                    if t == 5 { Cp::Long(v as i64) } else { Cp::Double(v) }
                }
                7 => Cp::Clase(l.u2()?),
                8 => Cp::Cadena(l.u2()?),
                9..=11 => Cp::Ref(t, l.u2()?, l.u2()?),
                12 => Cp::NomTipo(l.u2()?, l.u2()?),
                15 => Cp::Asa(l.u1()?, l.u2()?),
                16 => Cp::TipoMetodo(l.u2()?),
                17 | 18 => Cp::Din(l.u2()?, l.u2()?),
                19 | 20 => Cp::Modulo(l.u2()?),
                _ => return Err(format!("constante de tipo {t} desconocida")),
            });
            if doble {
                cp.push(Cp::Nada);
            }
        }
        let textos = cp.iter().map(|c| if let Cp::Utf(b) = c { Some(mutf8_texto(b).into()) } else { None }).collect();
        Ok(Constantes { cp, textos, ..Default::default() })
    }
    fn get(&self, i: u16) -> &Cp {
        self.cp.get(i as usize).unwrap_or(&Cp::Nada)
    }
    pub fn texto(&self, i: u16) -> R<Nom> {
        self.textos.get(i as usize).and_then(|t| t.clone()).ok_or_else(|| format!("constante {i}: se esperaba texto"))
    }
    pub fn clase(&self, i: u16) -> R<Nom> {
        let n = self.clase_leida(i)?;
        Ok(match self.mapa.get() { Some(m) => m.clase(&n), None => n })
    }
    fn clase_leida(&self, i: u16) -> R<Nom> {
        match self.get(i) {
            Cp::Clase(n) => self.texto(*n),
            _ => Err(format!("constante {i}: se esperaba clase")),
        }
    }
    fn clase_opc(&self, i: u16) -> R<Option<Nom>> {
        if i == 0 { Ok(None) } else { self.clase(i).map(Some) }
    }
    fn nom_tipo(&self, i: u16) -> R<(Nom, Nom)> {
        match self.get(i) {
            Cp::NomTipo(a, b) => Ok((self.texto(*a)?, self.texto(*b)?)),
            _ => Err(format!("constante {i}: se esperaba nombre y tipo")),
        }
    }
    pub fn campo(&self, i: u16) -> R<RefC> {
        let c = self.campo_leido(i)?;
        Ok(match self.mapa.get() { Some(m) => m.ref_c(c), None => c })
    }
    pub fn metodo(&self, i: u16) -> R<RefM> {
        let r = self.metodo_leido(i)?;
        Ok(match self.mapa.get() { Some(m) => m.ref_m(r), None => r })
    }
    fn campo_leido(&self, i: u16) -> R<RefC> {
        match self.get(i) {
            Cp::Ref(9, c, nt) => {
                let (n, d) = self.nom_tipo(*nt)?;
                Ok(RefC { clase: self.clase_leida(*c)?, nombre: n, tipo: tipo_desc(&d).ok_or("descriptor de campo no válido")? })
            }
            _ => Err(format!("constante {i}: se esperaba campo")),
        }
    }
    fn metodo_leido(&self, i: u16) -> R<RefM> {
        match self.get(i) {
            Cp::Ref(t @ (10 | 11), c, nt) => {
                let (n, d) = self.nom_tipo(*nt)?;
                Ok(RefM {
                    clase: tipo_de_ref(&*self.clase_leida(*c)?).ok_or("clase no válida")?,
                    nombre: n,
                    tipo: metodo_desc(&d).ok_or("descriptor de método no válido")?,
                    desc: d,
                    interfaz: *t == 11,
                })
            }
            _ => Err(format!("constante {i}: se esperaba método")),
        }
    }
    fn asa(&self, i: u16) -> R<Asa> {
        match self.get(i) {
            Cp::Asa(k @ 1..=4, r) => Ok(Asa::Campo(*k, Arc::new(self.campo_leido(*r)?))),
            Cp::Asa(k @ 5..=9, r) => Ok(Asa::Metodo(*k, Arc::new(self.metodo_leido(*r)?))),
            _ => Err(format!("constante {i}: se esperaba asa de método")),
        }
    }
    pub fn dinamica(&self, i: u16, prof: u32) -> R<Dinamica> {
        let d = self.dinamica_leida(i, prof)?;
        Ok(match self.mapa.get() { Some(m) => m.dinamica(d), None => d })
    }
    pub fn constante(&self, i: u16, prof: u32) -> R<Constante> {
        let c = self.constante_leida(i, prof)?;
        Ok(match self.mapa.get() { Some(m) => m.constante(c), None => c })
    }
    fn dinamica_leida(&self, i: u16, prof: u32) -> R<Dinamica> {
        let Cp::Din(b, nt) = self.get(i) else { return Err(format!("constante {i}: se esperaba dinámica")) };
        if prof > 8 {
            return Err("constantes dinámicas demasiado anidadas".into());
        }
        let (nombre, desc) = self.nom_tipo(*nt)?;
        let (a, args) = self.arranques.get(*b as usize).ok_or("método de arranque inexistente")?;
        Ok(Dinamica {
            nombre,
            desc,
            arranque: self.asa(*a)?,
            args: args.iter().map(|x| self.constante_leida(*x, prof + 1)).collect::<R<_>>()?,
        })
    }
    fn constante_leida(&self, i: u16, prof: u32) -> R<Constante> {
        Ok(Constante::Lit(match self.get(i) {
            Cp::Int(v) => Lit::Int(*v),
            Cp::Float(v) => Lit::Float(*v),
            Cp::Long(v) => Lit::Long(*v),
            Cp::Double(v) => Lit::Double(*v),
            Cp::Cadena(u) => match self.get(*u) {
                Cp::Utf(b) => Lit::Cadena(mutf8(b).into()),
                _ => return Err("cadena no válida".into()),
            },
            Cp::Clase(u) => Lit::Clase(tipo_de_ref(&*self.texto(*u)?).ok_or("clase no válida")?),
            Cp::Asa(..) => return Ok(Constante::Asa(self.asa(i)?)),
            Cp::TipoMetodo(u) => return Ok(Constante::TipoMetodo(self.texto(*u)?)),
            Cp::Din(..) => return Ok(Constante::Dinamica(Arc::new(self.dinamica_leida(i, prof)?))),
            _ => return Err(format!("constante {i} no cargable")),
        }))
    }
}

impl CodigoJvm {
    pub fn renombrar(&mut self, m: &Arc<Mapa>) {
        // Todos los métodos de una clase comparten las constantes.
        let _ = self.cons.mapa.set(m.clone());
        for t in &mut self.tabla { t.3 = t.3.as_ref().map(|n| m.clase(n)) }
        for v in &mut self.vars { (v.tipo, v.desc) = (m.tipo(&v.tipo), m.tipo(&v.desc)) }
    }
}

struct Atrib<'a> {
    nombre: Nom,
    datos: &'a [u8],
}

fn atributos<'a>(l: &mut Lector<'a>, c: &Constantes) -> R<Vec<Atrib<'a>>> {
    let n = l.u2()?;
    let mut v = vec![];
    for _ in 0..n {
        let nombre = c.texto(l.u2()?)?;
        let t = l.u4()? as usize;
        v.push(Atrib { nombre, datos: l.bytes(t)? });
    }
    Ok(v)
}

fn valor_anot(l: &mut Lector, c: &Constantes, prof: u32) -> R<ValorAnot> {
    if prof > 16 {
        return Err("anotación demasiado anidada".into());
    }
    let t = l.u1()?;
    Ok(match t {
        b'e' => ValorAnot::Enum(tipo_desc(&*c.texto(l.u2()?)?).ok_or("tipo de anotación")?, c.texto(l.u2()?)?),
        b'c' => ValorAnot::Lit(Lit::Clase(tipo_desc(&*c.texto(l.u2()?)?).ok_or("clase de anotación")?), Tipo::clase("java/lang/Class")),
        b'@' => ValorAnot::Anot(anot(l, c, prof + 1)?),
        b'[' => {
            let n = l.u2()?;
            let mut v = vec![];
            for _ in 0..n {
                v.push(valor_anot(l, c, prof + 1)?);
            }
            ValorAnot::Lista(v)
        }
        b's' => {
            let i = l.u2()?;
            match c.get(i) {
                Cp::Utf(b) => ValorAnot::Lit(Lit::Cadena(mutf8(b).into()), Tipo::cadena()),
                _ => return Err("cadena de anotación".into()),
            }
        }
        _ => {
            let tipo = tipo_desc(&(t as char).to_string()).ok_or("tipo de valor de anotación")?;
            match c.constante(l.u2()?, 9)? {
                Constante::Lit(x) => ValorAnot::Lit(x, tipo),
                _ => return Err("valor de anotación".into()),
            }
        }
    })
}

fn anot(l: &mut Lector, c: &Constantes, prof: u32) -> R<Anot> {
    let tipo = tipo_desc(&*c.texto(l.u2()?)?).ok_or("tipo de anotación")?;
    let n = l.u2()?;
    let mut valores = vec![];
    for _ in 0..n {
        let k = c.texto(l.u2()?)?;
        valores.push((k, valor_anot(l, c, prof)?));
    }
    Ok(Anot { tipo, valores })
}

fn anots(d: &[u8], c: &Constantes, v: &mut Vec<Anot>) -> R<()> {
    let mut l = Lector::nuevo(d);
    for _ in 0..l.u2()? {
        v.push(anot(&mut l, c, 0)?);
    }
    Ok(())
}

fn texto_u2(d: &[u8], c: &Constantes) -> R<Nom> {
    c.texto(Lector::nuevo(d).u2()?)
}

fn codigo(d: &[u8], c: &Arc<Constantes>) -> R<CodigoJvm> {
    let mut l = Lector::nuevo(d);
    let max_pila = l.u2()? as u32;
    let max_loc = l.u2()? as u32;
    let n = l.u4()? as usize;
    let codigo = l.bytes(n)?.to_vec();
    let mut tabla = vec![];
    for _ in 0..l.u2()? {
        let (a, b, h, t) = (l.u2()? as u32, l.u2()? as u32, l.u2()? as u32, l.u2()?);
        tabla.push((a, b, h, c.clase_opc(t)?));
    }
    let mut vars: Vec<VarLocal> = vec![];
    // Los atributos de depuración dañados no impiden leer el código.
    if let Ok(ats) = atributos(&mut l, c) {
        let mut tabla_vars = |d: &[u8], generico: bool| -> R<()> {
            let mut l = Lector::nuevo(d);
            for _ in 0..l.u2()? {
                let (ini, largo) = (l.u2()? as u32, l.u2()? as u32);
                let (nombre, t, idx) = (c.texto(l.u2()?)?, c.texto(l.u2()?)?, l.u2()? as u32);
                let Some(tipo) = tipo_desc(&t) else { continue };
                if generico {
                    if let Some(v) = vars.iter_mut().find(|v| v.idx == idx && v.ini == ini && v.nombre == nombre) {
                        v.tipo = tipo;
                    }
                } else {
                    vars.push(VarLocal { ini, fin: ini + largo, nombre, desc: tipo.clone(), tipo, idx });
                }
            }
            Ok(())
        };
        for a in ats.iter().filter(|a| &*a.nombre == "LocalVariableTable") {
            let _ = tabla_vars(a.datos, false);
        }
        for a in ats.iter().filter(|a| &*a.nombre == "LocalVariableTypeTable") {
            let _ = tabla_vars(a.datos, true);
        }
    }
    Ok(CodigoJvm { cons: c.clone(), codigo, max_pila, max_loc, tabla, vars })
}

fn miembro_saltar(l: &mut Lector) -> R<()> {
    l.bytes(6)?;
    for _ in 0..l.u2()? {
        l.u2()?;
        let n = l.u4()? as usize;
        l.bytes(n)?;
    }
    Ok(())
}

fn modulo(d: &[u8], c: &Constantes) -> R<Modulo> {
    let nombre_mod = |i: u16| match c.get(i) {
        Cp::Modulo(n) => Ok(c.texto(*n)?.replace('/', ".")),
        _ => Err("módulo no válido".to_string()),
    };
    let mut l = Lector::nuevo(d);
    let nombre = nombre_mod(l.u2()?)?;
    let abierto = l.u2()? & 0x20 != 0;
    l.u2()?;
    let mut lineas = vec![];
    for _ in 0..l.u2()? {
        let (m, f, _) = (nombre_mod(l.u2()?)?, l.u2()?, l.u2()?);
        if f & 0x8000 == 0 {
            let t = if f & 0x20 != 0 { "transitive " } else { "" };
            let s = if f & 0x40 != 0 { "static " } else { "" };
            lineas.push(format!("requires {t}{s}{m};"));
        }
    }
    for clave in ["exports", "opens"] {
        for _ in 0..l.u2()? {
            let (p, _) = (nombre_mod(l.u2()?)?, l.u2()?);
            let mut a = vec![];
            for _ in 0..l.u2()? {
                a.push(nombre_mod(l.u2()?)?);
            }
            lineas.push(if a.is_empty() { format!("{clave} {p};") } else { format!("{clave} {p} to {};", a.join(", ")) });
        }
    }
    let punto = |n: Nom| n.replace(['/', '$'], ".");
    for _ in 0..l.u2()? {
        lineas.push(format!("uses {};", punto(c.clase(l.u2()?)?)));
    }
    for _ in 0..l.u2()? {
        let s = punto(c.clase(l.u2()?)?);
        let mut a = vec![];
        for _ in 0..l.u2()? {
            a.push(punto(c.clase(l.u2()?)?));
        }
        lineas.push(format!("provides {s} with {};", a.join(", ")));
    }
    Ok(Modulo { nombre, abierto, lineas })
}

pub fn leer(b: &[u8]) -> R<Clase> {
    let mut l = Lector::nuevo(b);
    if l.u4()? != 0xCAFE_BABE {
        return Err("no es un archivo .class".into());
    }
    let menor = l.u2()?;
    let version = l.u2()?;
    let mut cons = Constantes::leer(&mut l)?;
    let mut cl = Clase { version, ..Default::default() };
    if menor == 0xffff {
        cl.avisos.push("compilada con características preliminares".into());
    }
    cl.acceso = l.u2()? as u32;
    cl.nombre = Nom0(cons.clase(l.u2()?)?);
    cl.superc = cons.clase_opc(l.u2()?)?;
    for _ in 0..l.u2()? {
        cl.interfaces.push(cons.clase(l.u2()?)?);
    }
    let miembros = l.p;
    for _ in 0..2 {
        for _ in 0..l.u2()? {
            miembro_saltar(&mut l)?;
        }
    }
    let ats = atributos(&mut l, &cons)?;
    let mut tipo_anots = 0usize;
    for a in &ats {
        if &*a.nombre == "BootstrapMethods" {
            let mut l = Lector::nuevo(a.datos);
            for _ in 0..l.u2()? {
                let m = l.u2()?;
                let mut v = vec![];
                for _ in 0..l.u2()? {
                    v.push(l.u2()?);
                }
                cons.arranques.push((m, v));
            }
        }
    }
    for a in &ats {
        let r = atributo_clase(&mut cl, a, &cons, &mut tipo_anots);
        if let Err(e) = r {
            cl.avisos.push(format!("atributo {} ilegible: {e}", a.nombre));
        }
    }
    let cons = Arc::new(cons);
    let mut l = Lector::en(b, miembros);
    for _ in 0..l.u2()? {
        let acceso = l.u2()? as u32;
        let nombre = cons.texto(l.u2()?)?;
        let desc = tipo_desc(&*cons.texto(l.u2()?)?).ok_or("descriptor de campo no válido")?;
        let mut f = Campo { nombre, desc, acceso, firma: None, valor: None, kotlin: None, anots: vec![] };
        for a in atributos(&mut l, &cons)? {
            let r = (|| {
                match &*a.nombre {
                    "ConstantValue" => {
                        if let Constante::Lit(v) = cons.constante(Lector::nuevo(a.datos).u2()?, 9)? {
                            f.valor = Some(v);
                        }
                    }
                    "Signature" => f.firma = Some(texto_u2(a.datos, &cons)?),
                    "RuntimeVisibleAnnotations" | "RuntimeInvisibleAnnotations" => anots(a.datos, &cons, &mut f.anots)?,
                    "RuntimeVisibleTypeAnnotations" | "RuntimeInvisibleTypeAnnotations" => tipo_anots += 1,
                    _ => {}
                }
                R::Ok(())
            })();
            if let Err(e) = r {
                cl.avisos.push(format!("campo {}: atributo {} ilegible: {e}", f.nombre, a.nombre));
            }
        }
        cl.campos.push(f);
    }
    for _ in 0..l.u2()? {
        let acceso = l.u2()? as u32;
        let nombre = cons.texto(l.u2()?)?;
        let desc = cons.texto(l.u2()?)?;
        let tipo = metodo_desc(&desc).ok_or("descriptor de método no válido")?;
        let mut m = Metodo {
            nombre,
            desc,
            tipo,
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
        for a in atributos(&mut l, &cons)? {
            let r = (|| {
                match &*a.nombre {
                    "Code" => {
                        m.cuerpo = match codigo(a.datos, &cons) {
                            Ok(c) => Cuerpo::Jvm(Arc::new(c)),
                            Err(e) => Cuerpo::Malo(e),
                        }
                    }
                    "Signature" => m.firma = Some(texto_u2(a.datos, &cons)?),
                    "Exceptions" => {
                        let mut l = Lector::nuevo(a.datos);
                        for _ in 0..l.u2()? {
                            m.lanza.push(cons.clase(l.u2()?)?);
                        }
                    }
                    "RuntimeVisibleAnnotations" | "RuntimeInvisibleAnnotations" => anots(a.datos, &cons, &mut m.anots)?,
                    "RuntimeVisibleParameterAnnotations" | "RuntimeInvisibleParameterAnnotations" => {
                        let mut l = Lector::nuevo(a.datos);
                        for i in 0..l.u1()? as usize {
                            if m.anots_param.len() <= i {
                                m.anots_param.push(vec![]);
                            }
                            for _ in 0..l.u2()? {
                                let x = anot(&mut l, &cons, 0)?;
                                m.anots_param[i].push(x);
                            }
                        }
                    }
                    "AnnotationDefault" => m.defecto = Some(valor_anot(&mut Lector::nuevo(a.datos), &cons, 0)?),
                    "MethodParameters" => {
                        let mut l = Lector::nuevo(a.datos);
                        for _ in 0..l.u1()? {
                            let (n, f) = (l.u2()?, l.u2()? as u32);
                            m.nombres_param.push((if n == 0 { None } else { Some(cons.texto(n)?) }, f));
                        }
                    }
                    "RuntimeVisibleTypeAnnotations" | "RuntimeInvisibleTypeAnnotations" => tipo_anots += 1,
                    _ => {}
                }
                R::Ok(())
            })();
            if let Err(e) = r {
                cl.avisos.push(format!("método {}: atributo {} ilegible: {e}", m.nombre, a.nombre));
            }
        }
        cl.metodos.push(m);
    }
    if tipo_anots > 0 {
        cl.avisos.push(format!("{tipo_anots} atributos con anotaciones de tipo (TYPE_USE) no se muestran"));
    }
    Ok(cl)
}

fn atributo_clase(cl: &mut Clase, a: &Atrib, cons: &Constantes, tipo_anots: &mut usize) -> R<()> {
    let mut l = Lector::nuevo(a.datos);
    match &*a.nombre {
        "Signature" => cl.firma = Some(texto_u2(a.datos, cons)?),
        "RuntimeVisibleAnnotations" | "RuntimeInvisibleAnnotations" => anots(a.datos, cons, &mut cl.anots)?,
        "RuntimeVisibleTypeAnnotations" | "RuntimeInvisibleTypeAnnotations" => *tipo_anots += 1,
        "InnerClasses" => {
            for _ in 0..l.u2()? {
                let (i, e, n, acceso) = (l.u2()?, l.u2()?, l.u2()?, l.u2()? as u32);
                cl.internas.push(Interna {
                    nombre: cons.clase(i)?,
                    externa: cons.clase_opc(e)?,
                    simple: if n == 0 { None } else { Some(cons.texto(n)?) },
                    acceso,
                });
            }
        }
        "EnclosingMethod" => {
            let (c, m) = (cons.clase(l.u2()?)?, l.u2()?);
            cl.encierra = Some((c, if m == 0 { None } else { Some(cons.nom_tipo(m)?) }));
        }
        "PermittedSubclasses" => {
            for _ in 0..l.u2()? {
                cl.permitidas.push(cons.clase(l.u2()?)?);
            }
        }
        "Record" => {
            let mut v = vec![];
            for _ in 0..l.u2()? {
                let nombre = cons.texto(l.u2()?)?;
                let desc = tipo_desc(&*cons.texto(l.u2()?)?).ok_or("descriptor de componente")?;
                let mut c = Componente { nombre, desc, firma: None, anots: vec![] };
                for a in atributos(&mut l, cons)? {
                    match &*a.nombre {
                        "Signature" => c.firma = Some(texto_u2(a.datos, cons)?),
                        "RuntimeVisibleAnnotations" | "RuntimeInvisibleAnnotations" => anots(a.datos, cons, &mut c.anots)?,
                        _ => {}
                    }
                }
                v.push(c);
            }
            cl.componentes = Some(v);
        }
        "Module" => cl.modulo = Some(modulo(a.datos, cons)?),
        "Deprecated" => cl.obsoleta = true,
        _ => {}
    }
    Ok(())
}
