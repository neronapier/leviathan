//! Lo que el usuario corrige: nombres, firmas y tipos.
//!
//! Se guardan en `correcciones.json`, en la carpeta de resultados, sin depender de ningún orden: el programa se identifica
//! por la huella de su contenido y cada cosa por algo que no cambia al repetir el análisis:
//! - `f@401000`: la función que empieza en esa dirección;
//! - `d@404010`: el dato que hay en esa dirección;
//! - `t@401000:1`: el tipo al que apunta el primer parámetro de esa función (véase `lev_proyecto::Ancla`);
//! - `t@u1`: la primera estructura que ha definido el usuario.
//!
//! Una firma o un tipo son una petición: si el código los contradice se quedan sin aplicar y se dice. Si se aplican pero no
//! se pueden comprobar, todo lo que cambia por ellos queda en N1.
use crate::modelo::{sanear, Programa};
use crate::verificar::{Informe, Nivel};
use lev_nucleo::c::Ty;
use lev_nucleo::convenio::{Arq, Convenio};
use lev_nucleo::func::{Lugar, Pedida, Ret};
use lev_proyecto::material as m;
use lev_proyecto::{texto, Ancla, CampoPropio, CorreccionTipos, Papel, Propia, QueHay};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

pub const ARCHIVO: &str = "correcciones.json";
const VERSION: u32 = 2;

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct DeFuncion {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub nombre: Option<String>,
    /// Prototipo de C: `int suma(struct cuenta *c, uint64_t n)`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub firma: Option<String>,
    /// Las estructuras que cita `firma`, por su identidad: el nombre que tenían puede cambiar.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub estructuras: BTreeMap<String, String>,
}
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct DeTipo {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub nombre: Option<String>,
    /// Desplazamiento en hexadecimal -> nombre del campo.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub campos: BTreeMap<String, String>,
}
/// Una estructura definida por el usuario, en C: `struct cuenta { int id; char nombre[24]; struct cuenta *otra; }`.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct DeEstructura {
    pub definicion: String,
    /// La recuperada a la que sustituye, por su identidad.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sobre: Option<String>,
    /// Las que cita, por su identidad.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub estructuras: BTreeMap<String, String>,
}
/// Lo que es un dato: `struct cuenta`, o `struct cuenta *` si apunta a una.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct DeDato {
    pub tipo: String,
    pub estructura: String,
}
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct DePrograma {
    pub funciones: BTreeMap<String, DeFuncion>,
    pub datos: BTreeMap<String, String>,
    pub tipos: BTreeMap<String, DeTipo>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub estructuras: BTreeMap<String, DeEstructura>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub tipos_de_datos: BTreeMap<String, DeDato>,
    /// Los nombres que propuso una IA y el usuario aceptó: identidad (de un campo, con `+` y su desplazamiento) -> modelo.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub ia: BTreeMap<String, String>,
}
impl DePrograma {
    /// Con qué identidad se corrige ese tipo: la de entonces si ya se corrigió.
    pub fn clave_de(&self, p: &Programa, t: &lev_proyecto::Tipo) -> Option<String> {
        self.tipos.keys().find(|k| ancla(k).and_then(|a| a.buscar(&p.tipos)).is_some_and(|k| p.tipos[k].nombre == t.nombre)).cloned().or_else(|| Ancla::de(t).map(|a| id_tipo(&a)))
    }
    /// Qué cita esa identidad de tipo, además de su propia definición.
    fn citan(&self, id: &str) -> Option<String> {
        let en = |m: &BTreeMap<String, String>| m.values().any(|x| x == id);
        self.funciones.iter().find(|f| en(&f.1.estructuras)).map(|f| format!("la firma de {}", f.0))
            .or_else(|| self.estructuras.iter().find(|e| e.0 != id && en(&e.1.estructuras)).map(|e| e.1.definicion.split('{').next().unwrap_or_default().trim().to_string()))
            .or_else(|| self.tipos_de_datos.iter().find(|d| d.1.estructura == id).map(|d| format!("el dato {}", d.0)))
    }
}
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Correcciones {
    pub version: u32,
    /// Huella del contenido -> lo corregido en ese programa.
    pub programas: BTreeMap<String, DePrograma>,
    /// Huella del contenido -> nombres en un programa de Java, .NET, Python, Lua, JavaScript o WebAssembly: la identidad en el
    /// grafo (`t@`, `f@`, `k@`, `d@`), o `v@<función>|<variable>`, -> el nombre nuevo.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub gestionados: BTreeMap<String, lev_comun::Pedidos>,
}

pub fn id_funcion(d: u64) -> String { format!("f@{d:x}") }
pub fn id_dato(d: u64) -> String { format!("d@{d:x}") }
pub fn id_tipo(a: &Ancla) -> String { format!("t@{}", a.texto()) }
fn dir(id: &str, clase: &str) -> Option<u64> {
    u64::from_str_radix(id.strip_prefix(clase)?, 16).ok()
}
fn ancla(id: &str) -> Option<Ancla> {
    Ancla::leer(id.strip_prefix("t@")?)
}
/// ¿Sirve como nombre de C para algo del programa?
pub fn nombre_valido(n: &str) -> Result<(), String> {
    if crate::gui::reservada(n) || n == "main" {
        return Err(format!("{n} es una palabra reservada de C."));
    }
    if n.len() > 200 || !texto::es_nombre(n) {
        return Err("Usa solo letras sin tilde, números y guion bajo, sin empezar por un número.".into());
    }
    if texto::de_cabecera(n) || lev_nucleo::c::PRELUDIO.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').any(|w| w == n) {
        return Err(format!("{n} ya lo declaran las cabeceras de C."));
    }
    Ok(())
}

impl Correcciones {
    /// Un archivo que no se entiende se aparta sin borrarlo, y se dice.
    pub fn cargar(carpeta: &Path) -> (Self, Option<String>) {
        let r = carpeta.join(ARCHIVO);
        let Ok(b) = std::fs::read(&r) else { return Default::default() };
        match serde_json::from_slice::<Self>(&b) {
            Ok(c) if c.version <= VERSION => (c, None),
            x => {
                let que = x.map_or_else(|e| e.to_string(), |c| format!("es de la versión {}", c.version));
                let a = (1..).map(|k| carpeta.join(format!("correcciones.apartado-{k}.json"))).find(|p| !p.exists()).unwrap_or_default();
                let donde = std::fs::rename(&r, &a).map_or_else(|_| ARCHIVO.into(), |_| a.display().to_string());
                (Self::default(), Some(format!("no se pudieron leer las correcciones guardadas ({que}): siguen en {donde}")))
            }
        }
    }
    pub fn guardar(&self, carpeta: &Path) -> Result<(), String> {
        let c = Correcciones { version: VERSION, ..self.clone() };
        let r = serde_json::to_vec_pretty(&c).map_err(anyhow::Error::from).and_then(|b| crate::persistencia::escribir_entero(&carpeta.join(ARCHIVO), &b));
        r.map_err(|e| format!("No se pudieron guardar las correcciones: {e:#}"))
    }
    pub fn de(&self, huella: &str) -> DePrograma {
        self.programas.get(huella).cloned().unwrap_or_default()
    }
    fn mia(&mut self, p: &Programa) -> &mut DePrograma {
        self.programas.entry(p.huella.clone()).or_default()
    }
    /// Quita lo que haya quedado vacío: sin correcciones, el resultado es el de siempre.
    fn limpiar(&mut self) {
        for p in self.programas.values_mut() {
            p.funciones.retain(|_, f| f.nombre.is_some() || f.firma.is_some());
            p.tipos.retain(|_, t| t.nombre.is_some() || !t.campos.is_empty());
            let (f, t) = (&p.funciones, &p.tipos);
            p.ia.retain(|id, _| match id.rsplit_once('+') {
                Some((t2, d)) => t.get(t2).is_some_and(|x| x.campos.contains_key(d)),
                None => f.get(id).is_some_and(|x| x.nombre.is_some()),
            });
        }
        self.programas.retain(|_, p| *p != DePrograma::default());
        self.gestionados.retain(|_, p| !p.is_empty());
    }

    /// Nombra algo de un programa gestionado. Un nombre vacío devuelve el que tenía. Si se puede poner lo dice el motor.
    pub fn nombrar_gestionado(&mut self, huella: &str, id: &str, n: &str) -> Result<(), String> {
        if n.len() > 200 { return Err("El nombre es demasiado largo.".into()) }
        let m = self.gestionados.entry(huella.into()).or_default();
        if n.is_empty() { m.remove(id); } else { m.insert(id.into(), n.into()); }
        self.limpiar();
        Ok(())
    }
    /// La identidad de una variable que se ve con ese nombre: si ya se cambió, la que tenía.
    pub fn id_variable(&self, huella: &str, funcion: &str, nombre: &str) -> String {
        use lev_comun::grafo::renombrar::{de_local, local};
        self.gestionados.get(huella).and_then(|m| m.iter().find(|(i, n)| *n == nombre && de_local(i).is_some_and(|x| x.0 == funcion))).map_or_else(|| local(funcion, nombre), |x| x.0.clone())
    }
    /// Un nombre vacío devuelve el del archivo.
    pub fn nombrar(&mut self, p: &Programa, d: u64, n: &str) -> Result<(), String> {
        let f = p.funciones.iter().find(|f| f.dir == d).ok_or("Ahí no empieza ninguna función.")?;
        if !n.is_empty() && f.id != n {
            nombre_valido(n)?;
            if f.id == "main" { return Err("El nombre de main no se puede cambiar: lo necesita el enlazador.".into()) }
            libre(p, n)?;
        }
        self.mia(p).funciones.entry(id_funcion(d)).or_default().nombre = (!n.is_empty()).then(|| n.to_string());
        self.mia(p).ia.remove(&id_funcion(d));
        self.limpiar();
        Ok(())
    }
    /// El nombre que se acaba de poner ahí lo propuso una IA. Si el usuario pone otro, deja de ser suyo.
    pub fn de_ia(&mut self, huella: &str, id: &str, modelo: &str) {
        if let Some(p) = self.programas.get_mut(huella) { p.ia.insert(id.into(), modelo.into()); }
        self.limpiar();
    }
    pub fn nombrar_dato(&mut self, p: &Programa, d: u64, n: &str) -> Result<(), String> {
        if !p.globales.iter().any(|g| g.dir == d) { return Err("Ahí no hay ningún dato con nombre.".into()) }
        if n.is_empty() {
            self.mia(p).datos.remove(&id_dato(d));
        } else {
            nombre_valido(n)?;
            libre(p, n)?;
            self.mia(p).datos.insert(id_dato(d), n.into());
        }
        self.limpiar();
        Ok(())
    }
    /// Nombre de una estructura o, con `campo`, el del campo que hay en ese desplazamiento.
    pub fn nombrar_tipo(&mut self, p: &Programa, tipo: &str, campo: Option<u64>, n: &str) -> Result<(), String> {
        let t = p.tipos.iter().find(|t| t.nombre == tipo).ok_or_else(|| format!("No hay ningún tipo que se llame {tipo}."))?;
        if !n.is_empty() {
            nombre_valido(n)?;
            if p.funciones.iter().any(|f| f.id == n) { return Err(format!("{n} ya es una función.")) }
            match campo {
                None if p.tipos.iter().any(|x| x.nombre == n) => return Err(format!("{n} ya es otro tipo.")),
                Some(d) if !t.campos.iter().any(|c| c.desp == d) => return Err(format!("{tipo} no tiene ningún campo en +0x{d:x}.")),
                Some(_) if t.campos.iter().any(|c| c.nombre == n) => return Err(format!("{tipo} ya tiene un campo que se llama {n}.")),
                _ => {}
            }
        }
        // Si ya se corrigió, con la misma identidad que entonces.
        let mia = self.mia(p);
        let clave = mia.clave_de(p, t).ok_or_else(|| format!("{tipo} solo se ve dentro de una función: no tiene una identidad que se conserve."))?;
        if let Some(d) = campo { mia.ia.remove(&format!("{clave}+{d:x}")); }
        let c = mia.tipos.entry(clave).or_default();
        // También los que se acaban de poner, que el programa aún no lleva.
        if let Some(d) = campo && !n.is_empty() && c.campos.iter().any(|(k, x)| x == n && *k != format!("{d:x}")) { return Err(format!("{tipo} ya tiene un campo que se llama {n}.")) }
        match campo {
            None => c.nombre = (!n.is_empty()).then(|| n.to_string()),
            Some(d) if n.is_empty() => { c.campos.remove(&format!("{d:x}")); }
            Some(d) => { c.campos.insert(format!("{d:x}"), n.into()); }
        }
        self.limpiar();
        Ok(())
    }
    fn estructura(p: &Programa, s: &str) -> Result<String, String> {
        let y = p.tipos.iter().find(|y| y.nombre == s).ok_or_else(|| format!("No hay ninguna estructura que se llame {s}."))?;
        let a = Ancla::de(y).ok_or_else(|| format!("{s} solo se ve dentro de una función: no tiene una identidad que se conserve."))?;
        Ok(id_tipo(&a))
    }
    /// Define una estructura nueva, o cambia una que ya se definió. Con el nombre de una recuperada, la sustituye.
    pub fn definir(&mut self, p: &Programa, t: &str) -> Result<String, String> {
        let x = Definicion::leer(t, p.largo, 64)?;
        if let Some(e) = &p.sin_firmas { return Err(e.clone()) }
        nombre_valido(&x.nombre)?;
        libre(p, &x.nombre)?;
        if let Some(c) = x.campos.iter().find(|c| p.funciones.iter().any(|f| f.id == c.nombre)) { return Err(format!("{} ya es una función: el campo necesita otro nombre.", c.nombre)) }
        // Antes que nada las que ya definió, aunque el programa no se haya vuelto a abrir.
        let mia = self.mia(p);
        let previa = mia.estructuras.iter().find(|e| Definicion::leer(&e.1.definicion, p.largo, 64).is_ok_and(|d| d.nombre == x.nombre) && mia.tipos.get(e.0).is_none_or(|t| t.nombre.is_none())).map(|e| e.0.clone());
        let vista = p.tipos.iter().find(|y| y.nombre == x.nombre);
        if vista.is_some_and(|y| matches!(y.clase, lev_proyecto::ClaseTipo::Enumeracion { .. })) { return Err(format!("{} es una enumeración.", x.nombre)) }
        let de_vista = vista.map(|_| Self::estructura(p, &x.nombre)).transpose()?;
        let id = previa.or_else(|| de_vista.clone().filter(|i| mia.estructuras.contains_key(i))).unwrap_or_else(|| {
            (1u32..).map(|n| id_tipo(&Ancla::Propia(n))).find(|i| !mia.estructuras.contains_key(i) && !mia.tipos.contains_key(i) && mia.citan(i).is_none()).unwrap_or_default()
        });
        let mut estructuras = BTreeMap::new();
        for s in x.cita() { estructuras.insert(s.to_string(), if s == x.nombre { id.clone() } else { Self::estructura(p, s)? }); }
        let sobre = mia.estructuras.get(&id).and_then(|e| e.sobre.clone()).or(de_vista.filter(|i| *i != id));
        mia.tipos.remove(&id);
        mia.estructuras.insert(id.clone(), DeEstructura { definicion: t.trim().trim_end_matches(';').trim().into(), sobre, estructuras });
        Ok(id)
    }
    /// Quita una estructura del usuario; si sustituía a una recuperada, vuelve aquella.
    pub fn quitar_estructura(&mut self, p: &Programa, n: &str) -> Result<(), String> {
        let id = Self::estructura(p, n)?;
        let mia = self.mia(p);
        if !mia.estructuras.contains_key(&id) { return Err(format!("{n} no la has definido tú.")) }
        if let Some(q) = mia.citan(&id) { return Err(format!("{n} se usa en {q}: cámbialo antes.")) }
        mia.estructuras.remove(&id);
        mia.tipos.remove(&id);
        self.limpiar();
        Ok(())
    }
    /// Dice qué es un dato: `struct cuenta`, o `struct cuenta *`. Vacío, lo que se deduzca.
    pub fn tipar_dato(&mut self, p: &Programa, d: u64, t: &str) -> Result<(), String> {
        if !p.globales.iter().any(|g| g.dir == d) { return Err("Ahí no hay ningún dato con nombre.".into()) }
        if t.trim().is_empty() {
            self.mia(p).tipos_de_datos.remove(&id_dato(d));
        } else {
            let (n, _) = tipo_de_dato(t)?;
            let estructura = Self::estructura(p, n)?;
            self.mia(p).tipos_de_datos.insert(id_dato(d), DeDato { tipo: t.trim().into(), estructura });
        }
        self.limpiar();
        Ok(())
    }
    /// Una firma vacía devuelve la deducida. El nombre que lleve el prototipo también cuenta.
    pub fn firmar(&mut self, p: &Programa, d: u64, t: &str) -> Result<(), String> {
        let f = p.funciones.iter().find(|f| f.dir == d).ok_or("Ahí no empieza ninguna función.")?;
        if t.trim().is_empty() {
            if let Some(x) = self.mia(p).funciones.get_mut(&id_funcion(d)) { (x.firma, x.estructuras) = (None, BTreeMap::new()) }
            self.limpiar();
            return Ok(());
        }
        let x = Prototipo::leer(t, p.largo)?;
        if let Some(e) = &p.sin_firmas { return Err(e.clone()) }
        let mut estructuras = BTreeMap::new();
        for s in x.estructuras() {
            estructuras.insert(s.to_string(), Self::estructura(p, s)?);
        }
        if !x.nombre.is_empty() && x.nombre != f.id { self.nombrar(p, d, &x.nombre)? }
        let c = self.mia(p).funciones.entry(id_funcion(d)).or_default();
        (c.firma, c.estructuras) = (Some(t.trim().trim_end_matches(';').trim().to_string()), estructuras);
        self.limpiar();
        Ok(())
    }
}
/// El nombre no lo usa nada del programa.
fn libre(p: &Programa, n: &str) -> Result<(), String> {
    let ya = p.funciones.iter().map(|f| &f.id).chain(p.externas.iter().map(|s| &s.nombre)).chain(p.globales.iter().map(|s| &s.nombre)).any(|x| x == n);
    if ya { Err(format!("{n} ya se usa en este programa.")) } else { Ok(()) }
}

// ---- Prototipos ----

#[derive(Clone, Debug, PartialEq)]
pub enum Tipo {
    Vacio,
    Valor(Ty),
    /// Puntero a elementos de ese tipo.
    Elementos(Ty),
    Estructura(String),
    /// Puntero a algo que no se sabe.
    Puntero,
}
impl Tipo {
    fn de_c(&self) -> String {
        match self {
            Tipo::Vacio => "void".into(),
            Tipo::Valor(t) => t.nombre().into(),
            Tipo::Elementos(t) => format!("{} *", t.nombre()),
            Tipo::Estructura(s) => format!("struct {s} *"),
            Tipo::Puntero => "void *".into(),
        }
    }
}
#[derive(Clone, Debug, PartialEq)]
pub struct Prototipo {
    pub nombre: String,
    pub ret: Tipo,
    pub params: Vec<(Tipo, Option<String>)>,
}
impl Prototipo {
    /// `largo`: bits de `long`.
    pub fn leer(t: &str, largo: u8) -> Result<Self, String> {
        let t = t.trim().trim_end_matches(';').trim();
        if t.len() > 4000 { return Err("El prototipo es demasiado largo.".into()) }
        let (cab, resto) = t.split_once('(').ok_or("Escribe un prototipo de C, como «int suma(int a, int b)».")?;
        if t.matches('(').count() != t.matches(')').count() { return Err("Falta cerrar un paréntesis.".into()) }
        let ps = resto.strip_suffix(')').filter(|p| !p.contains(['(', ')'])).ok_or("No se admiten punteros a función: usa «void *».")?;
        let (ret, nombre) = declaracion(cab, largo, true)?;
        let mut params = vec![];
        if !matches!(ps.trim(), "" | "void") {
            for x in ps.split(',') {
                if x.trim() == "..." { return Err("Las funciones con argumentos variables no se pueden corregir todavía.".into()) }
                let (t, n) = declaracion(x, largo, false)?;
                if t == Tipo::Vacio { return Err("Un parámetro no puede ser void.".into()) }
                if let Some(n) = &n {
                    if crate::gui::reservada(n) || !texto::es_nombre(n) { return Err(format!("{n} no sirve como nombre de parámetro.")) }
                    if params.iter().any(|p: &(Tipo, Option<String>)| p.1.as_ref() == Some(n)) { return Err(format!("Hay dos parámetros que se llaman {n}.")) }
                }
                params.push((t, n));
            }
        }
        if params.len() > 40 { return Err("Son demasiados parámetros.".into()) }
        Ok(Prototipo { nombre: nombre.unwrap_or_default(), ret, params })
    }
    fn estructuras(&self) -> FxHashSet<&str> {
        self.params.iter().map(|p| &p.0).chain([&self.ret]).filter_map(|t| if let Tipo::Estructura(s) = t { Some(&s[..]) } else { None }).collect()
    }
    pub fn escribir(&self, nombre: &str) -> String {
        let junta = |t: &Tipo, n: &str| { let t = t.de_c(); if n.is_empty() || t.ends_with('*') { format!("{t}{n}") } else { format!("{t} {n}") } };
        let ps: Vec<_> = self.params.iter().enumerate().map(|(k, (t, n))| junta(t, n.as_deref().unwrap_or(&format!("param_{}", k + 1)))).collect();
        format!("{}({})", junta(&self.ret, nombre), if ps.is_empty() { "void".into() } else { ps.join(", ") })
    }
    /// Dónde llega cada parámetro según el convenio, y qué se devuelve.
    pub fn pedida(&self, conv: &Convenio) -> Result<Pedida, String> {
        if conv.go.is_some() { return Err("Las firmas de Go salen del propio programa y no se corrigen.".into()) }
        let ancho = |t: &Tipo| match t { Tipo::Valor(t) => t.bits(), _ => conv.ptr };
        let apple = std::ptr::eq(conv, &lev_nucleo::convenio::APPLE64);
        let (mut e, mut f, mut pila) = (0usize, 0usize, conv.pila0);
        let mut params = vec![];
        for (n, (t, _)) in self.params.iter().enumerate() {
            let flot = matches!(t, Tipo::Valor(Ty::F(_)));
            let w = ancho(t);
            if conv.ptr == 32 && (w > 32 || flot) { return Err("En 32 bits solo se pueden corregir parámetros enteros de hasta 32 bits y punteros.".into()) }
            if flot && !(conv.arq.es_x86() || conv.arq == Arq::Arm64) { return Err("En esta arquitectura todavía no se pueden corregir los parámetros de coma flotante.".into()) }
            let w = if flot { w } else { w.max(32) };
            let l = if conv.comunes {
                match n {
                    n if n >= conv.fijos => Lugar::Pila(conv.pila0 + conv.hueco * (n - conv.fijos) as i64),
                    _ if flot => Lugar::Flotante(n as u8),
                    _ => Lugar::Entero(n as u8),
                }
            } else if conv.arq != Arq::X86 && flot && f < conv.flotantes.len() {
                f += 1;
                Lugar::Flotante(f as u8 - 1)
            } else if conv.arq != Arq::X86 && !flot && e < conv.fijos {
                e += 1;
                Lugar::Entero(e as u8 - 1)
            } else {
                if apple && w < 64 { return Err("En Apple ARM64 los parámetros cortos que van en la pila no se pueden corregir todavía.".into()) }
                pila += conv.hueco;
                Lugar::Pila(pila - conv.hueco)
            };
            params.push((l, w));
        }
        let ret = match &self.ret {
            Tipo::Vacio => Ret::Nada,
            Tipo::Valor(Ty::F(w)) => Ret::Flotante(*w),
            t => Ret::Entero(if ancho(t) == 64 { 64 } else { 32 }),
        };
        Ok(Pedida { params: Some(params), ret: Some(ret) })
    }
    /// ¿Devuelve la función lo que dice el prototipo?
    pub fn devuelve(&self, r: Ret) -> bool {
        match (&self.ret, r) {
            (Tipo::Vacio, Ret::Nada) => true,
            (Tipo::Valor(Ty::F(a)), Ret::Flotante(b)) => *a == b,
            (Tipo::Vacio | Tipo::Valor(Ty::F(_)), _) => false,
            (Tipo::Valor(t), Ret::Entero(w)) => if t.bits() == 64 { w == 64 } else { w <= 32 },
            (_, Ret::Entero(_)) => true,
            _ => false,
        }
    }
}
/// Tipo y nombre de `const unsigned char *texto`.
fn declaracion(t: &str, largo: u8, funcion: bool) -> Result<(Tipo, Option<String>), String> {
    let mal = || format!("No se entiende «{}».", t.trim());
    let t0 = t.replace('*', " * ").replace("[]", " [] ");
    let v: Vec<&str> = t0.split_whitespace().filter(|w| !matches!(*w, "const" | "volatile" | "restrict" | "register" | "static" | "extern")).collect();
    let mut k = 0;
    let (mut signo, mut largos, mut base, mut nombre_s) = (None, 0, None::<&str>, None);
    while let Some(w) = v.get(k) {
        match *w {
            "unsigned" if signo.is_none() => signo = Some(false),
            "signed" if signo.is_none() => signo = Some(true),
            "long" if largos < 2 && !matches!(base, Some(b) if b != "int") => largos += 1,
            "struct" if base.is_none() => { nombre_s = Some(*v.get(k + 1).filter(|n| texto::es_nombre(n)).ok_or_else(mal)?); base = Some("struct"); k += 1 }
            "void" | "bool" | "_Bool" | "char" | "short" | "float" | "double" | "int8_t" | "uint8_t" | "int16_t" | "uint16_t" | "int32_t" | "uint32_t" | "int64_t" | "uint64_t" | "size_t" | "ssize_t" | "uintptr_t" | "intptr_t" if base.is_none() => base = Some(w),
            "int" if matches!(base, None | Some("short")) => base = base.or(Some("int")),
            _ => break,
        }
        k += 1;
    }
    let s = signo.unwrap_or(true);
    let ent = |w: u8, s: bool| if s { Ty::I(w) } else { Ty::N(w) };
    let valor = match (base, largos) {
        (Some("double"), 0) => Some(Ty::F(64)),
        (Some("float"), 0) => Some(Ty::F(32)),
        (None | Some("int"), 1) => Some(ent(largo, s)),
        (None | Some("int"), 2) => Some(ent(64, s)),
        (None, 0) if signo.is_some() => Some(ent(32, s)),
        (Some("int"), 0) => Some(ent(32, s)),
        (Some("char"), 0) => Some(ent(8, s)),
        (Some("short"), 0) => Some(ent(16, s)),
        (Some("bool" | "_Bool"), 0) => Some(Ty::N(8)),
        (Some("void" | "struct"), 0) => None,
        (Some("size_t" | "uintptr_t"), 0) => Some(Ty::N(64)),
        (Some("ssize_t" | "intptr_t"), 0) => Some(Ty::I(64)),
        (Some(b), 0) if signo.is_none() => {
            let w = b.trim_start_matches('u').trim_start_matches("int").trim_end_matches("_t").parse().map_err(|_| mal())?;
            Some(ent(w, !b.starts_with('u')))
        }
        (None, 0) => return Err(match v.first() { Some(w) => format!("No se conoce el tipo {w}. Se admiten los enteros, float, double, void y «struct x *» de las estructuras recuperadas."), None => mal() }),
        _ => return Err(mal()),
    };
    if signo.is_some() && !matches!(base, None | Some("int" | "char" | "short")) { return Err(mal()) }
    let mut punteros = 0;
    while v.get(k) == Some(&"*") { punteros += 1; k += 1 }
    let nombre = v.get(k).filter(|w| texto::es_nombre(w)).map(|w| w.to_string());
    k += nombre.is_some() as usize;
    if v.get(k) == Some(&"[]") && !funcion { punteros += 1; k += 1 }
    if k != v.len() { return Err(mal()) }
    let tipo = match (punteros, valor, nombre_s) {
        (0, Some(t), _) => Tipo::Valor(t),
        (0, None, Some(s)) => return Err(format!("Una estructura entera no se puede pasar todavía: usa «struct {s} *».")),
        (0, None, None) => Tipo::Vacio,
        (1, Some(t), _) => Tipo::Elementos(t),
        (1, None, Some(s)) => Tipo::Estructura(s.into()),
        _ => Tipo::Puntero,
    };
    Ok((tipo, nombre))
}

/// `struct cuenta` o `struct cuenta *`: el nombre, y si es un puntero.
fn tipo_de_dato(t: &str) -> Result<(&str, bool), String> {
    let t = t.trim();
    let (t, puntero) = t.strip_suffix('*').map_or((t, false), |t| (t.trim_end(), true));
    t.strip_prefix("struct ").map(str::trim).filter(|n| texto::es_nombre(n)).map(|n| (n, puntero)).ok_or_else(|| "De un dato se dice que es «struct x» o que apunta a una, «struct x *».".into())
}
/// Lo que ocupa una estructura escrita en C.
#[derive(Clone, Debug, PartialEq)]
pub struct Definicion {
    pub nombre: String,
    pub campos: Vec<Declarado>,
    pub tam: u64,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Declarado {
    pub nombre: String,
    pub tipo: Tipo,
    pub desp: u64,
    pub ancho: u8,
    pub elementos: u32,
}
impl Definicion {
    /// Con la alineación natural, salvo que acabe en `__attribute__((packed))`. `largo` y `ptr`: bits de `long` y de un puntero.
    pub fn leer(t: &str, largo: u8, ptr: u8) -> Result<Self, String> {
        const MAX: u64 = 1 << 24;
        if t.len() > 1 << 18 { return Err("La definición es demasiado larga.".into()) }
        let mut limpio = String::with_capacity(t.len());
        let mut r = t;
        while let Some(k) = r.find("/*").into_iter().chain(r.find("//")).min() {
            limpio += &r[..k];
            limpio.push(' ');
            let bloque = r[k..].starts_with("/*");
            let fin = r[k + 2..].find(if bloque { "*/" } else { "\n" });
            if bloque && fin.is_none() { return Err("Falta cerrar un comentario.".into()) }
            r = fin.map_or("", |f| &r[k + 2 + f + if bloque { 2 } else { 0 }..]);
        }
        limpio += r;
        let mal = "Escribe una estructura de C, como «struct cuenta { int id; char nombre[24]; struct cuenta *otra; }».";
        let (cab, resto) = limpio.split_once('{').ok_or(mal)?;
        let (cuerpo, cola) = resto.rsplit_once('}').ok_or("Falta cerrar la llave.")?;
        let nombre = cab.trim().strip_prefix("struct").filter(|r| r.starts_with(char::is_whitespace)).map(str::trim).filter(|n| texto::es_nombre(n)).ok_or(mal)?;
        let junta = match cola.split_whitespace().collect::<String>().trim_end_matches(';') { "" => false, "__attribute__((packed))" => true, _ => return Err(mal.into()) };
        let (mut campos, mut d, mut ali) = (Vec::<Declarado>::new(), 0u64, 1u64);
        for x in cuerpo.split(';').map(str::trim).filter(|x| !x.is_empty()) {
            if x.contains(',') { return Err("Declara cada campo por separado.".into()) }
            if x.contains(['{', '}', '(', ')', ':']) { return Err(format!("No se admiten uniones, campos de bits, punteros a función ni estructuras dentro de otras: «{x}».")) }
            let (x0, elementos) = match x.split_once('[') {
                None => (x, 1),
                Some((a, n)) => {
                    let n = n.strip_suffix(']').map(str::trim).filter(|n| !n.contains('[')).ok_or_else(|| format!("No se entiende «{x}»: solo se admiten listas de una dimensión."))?;
                    let v = n.strip_prefix("0x").map_or_else(|| n.parse().ok(), |h| u32::from_str_radix(h, 16).ok()).filter(|n| *n > 0 && (*n as u64) < MAX);
                    (a, v.ok_or_else(|| format!("«{n}» no sirve como número de elementos."))?)
                }
            };
            let (tipo, n) = declaracion(x0, largo, false)?;
            let n = n.ok_or_else(|| format!("Falta el nombre del campo en «{x}»."))?;
            if crate::gui::reservada(&n) { return Err(format!("{n} no sirve como nombre de campo.")) }
            if campos.iter().any(|c| c.nombre == n) { return Err(format!("Hay dos campos que se llaman {n}.")) }
            let ancho = match &tipo { Tipo::Vacio => return Err(format!("El campo {n} no puede ser void.")), Tipo::Valor(t) => t.bits(), _ => ptr } / 8;
            if !junta { d = d.next_multiple_of(ancho as u64); ali = ali.max(ancho as u64) }
            campos.push(Declarado { nombre: n, tipo, desp: d, ancho, elementos });
            d += ancho as u64 * elementos as u64;
            if d > MAX || campos.len() > 4096 { return Err("La estructura es demasiado grande.".into()) }
        }
        if campos.is_empty() { return Err("La estructura no tiene ningún campo.".into()) }
        Ok(Definicion { nombre: nombre.into(), campos, tam: d.next_multiple_of(ali) })
    }
    fn cita(&self) -> FxHashSet<&str> {
        self.campos.iter().filter_map(|c| if let Tipo::Estructura(s) = &c.tipo { Some(&s[..]) } else { None }).collect()
    }
}
/// Un tipo recuperado, escrito como lo escribiría el usuario para cambiarlo.
pub fn definicion(t: &lev_proyecto::Tipo, todos: &[lev_proyecto::Tipo]) -> String {
    use lev_proyecto::TipoCampo as T;
    let mut s = format!("struct {} {{\n", t.nombre);
    let (mut d, mut junta, mut ali) = (0, false, 1);
    let hueco = |s: &mut String, d: u64, n: u64| *s += &format!("    unsigned char relleno_{d:x}[{n}];\n");
    for c in &t.campos {
        if c.desp < d { continue }
        if c.desp > d { hueco(&mut s, d, c.desp - d) }
        let w = c.ancho as u32 * 8;
        let ty = match &c.tipo {
            T::Puntero(Some(k)) if todos.get(*k as usize).is_some() => format!("struct {} *", todos[*k as usize].nombre),
            T::Puntero(_) => "void *".into(),
            T::Flotante => if w == 32 { "float ".into() } else { "double ".into() },
            T::Entero { con_signo } => format!("{}int{w}_t ", if *con_signo == Some(true) { "" } else { "u" }),
        };
        s += &format!("    {ty}{}{};\n", c.nombre, if c.elementos > 1 { format!("[{}]", c.elementos) } else { String::new() });
        junta |= c.desp % c.ancho.max(1) as u64 != 0;
        ali = ali.max(c.ancho as u64);
        d = c.desp + c.ancho as u64 * c.elementos.max(1) as u64;
    }
    if let Some(n) = t.tam_reservado.filter(|n| *n > d && *n != d.next_multiple_of(ali)) { hueco(&mut s, d, n - d); }
    s + if junta { "} __attribute__((packed))" } else { "}" }
}

// ---- Aplicación ----

/// Lo corregido en un programa, ya entendido.
#[derive(Default)]
pub struct Aplicables {
    pub nombres: BTreeMap<u64, String>,
    /// Los que propuso una IA.
    pub ia: FxHashSet<u64>,
    pub datos: BTreeMap<u64, String>,
    pub firmas: BTreeMap<u64, (Prototipo, Pedida)>,
    pub tipos: CorreccionTipos,
    /// Lo que no se puede ni intentar: función y motivo.
    pub fallidas: BTreeMap<u64, String>,
}
impl Aplicables {
    pub fn nuevo(c: &DePrograma, conv: &Convenio, largo: u8, es_funcion: impl Fn(u64) -> bool) -> Self {
        let mut r = Self { ia: c.ia.keys().filter_map(|id| dir(id, "f@")).collect(), ..Default::default() };
        for (id, f) in &c.funciones {
            let Some(d) = dir(id, "f@").filter(|d| es_funcion(*d)) else { continue };
            // El archivo se puede editar a mano: todo se vuelve a comprobar.
            if let Some(n) = f.nombre.as_ref().filter(|n| nombre_valido(n).is_ok()) { r.nombres.insert(d, n.clone()); }
            let Some(t) = &f.firma else { continue };
            match Prototipo::leer(t, largo).and_then(|p| { let q = p.pedida(conv)?; Ok((p, q)) }) {
                Ok((p, q)) => {
                    for (papel, t) in p.params.iter().enumerate().map(|(k, x)| (Papel::Parametro(k as u16), &x.0)).chain([(Papel::Retorno, &p.ret)]) {
                        if let Tipo::Estructura(s) = t && let Some(a) = f.estructuras.get(s).and_then(|a| ancla(a)) { r.tipos.apuntan.push((d, papel, a)) }
                    }
                    r.firmas.insert(d, (p, q));
                }
                Err(e) => { r.fallidas.insert(d, e); }
            }
        }
        r.datos = c.datos.iter().filter(|x| nombre_valido(x.1).is_ok()).filter_map(|(id, n)| Some((dir(id, "d@")?, n.clone()))).collect();
        let de = |e: &BTreeMap<String, String>, s: &str| e.get(s).and_then(|a| ancla(a));
        for (id, e) in &c.estructuras {
            let (Some(Ancla::Propia(id)), Ok(x)) = (ancla(id), Definicion::leer(&e.definicion, largo, conv.ptr)) else { continue };
            if nombre_valido(&x.nombre).is_err() { continue }
            let campos = x.campos.iter().map(|c| CampoPropio {
                desp: c.desp, ancho: c.ancho, elementos: c.elementos, nombre: c.nombre.clone(),
                que: match &c.tipo {
                    Tipo::Valor(Ty::F(_)) => QueHay::Flotante,
                    Tipo::Valor(t) => QueHay::Entero { con_signo: matches!(t, Ty::I(_)) },
                    // Los punteros de 32 bits se escriben como enteros en todo el resultado.
                    _ if conv.ptr != 64 => QueHay::Entero { con_signo: false },
                    Tipo::Estructura(s) => QueHay::Puntero(de(&e.estructuras, s)),
                    _ => QueHay::Puntero(None),
                },
            }).collect();
            r.tipos.propias.push(Propia { id, nombre: x.nombre, sobre: e.sobre.as_ref().and_then(|a| ancla(a)), campos, tam: x.tam });
        }
        for (id, t) in &c.tipos_de_datos {
            if let (Some(d), Ok((_, puntero)), Some(a)) = (dir(id, "d@"), tipo_de_dato(&t.tipo), ancla(&t.estructura)) { r.tipos.datos.push((d, puntero, a)) }
        }
        for (id, t) in &c.tipos {
            let Some(a) = ancla(id) else { continue };
            if let Some(n) = t.nombre.as_ref().filter(|n| nombre_valido(n).is_ok()) { r.tipos.nombres.push((a, n.clone())) }
            r.tipos.campos.extend(t.campos.iter().filter(|x| nombre_valido(x.1).is_ok()).filter_map(|(d, n)| Some((a, u64::from_str_radix(d, 16).ok()?, n.clone()))));
        }
        r
    }
}

fn palabras<'a>(t: &'a str, v: &mut FxHashSet<&'a str>) {
    for (p, r) in texto::piezas(t) {
        match p {
            texto::Pieza::Nombre | texto::Pieza::Ajeno => { v.insert(&t[r]); }
            texto::Pieza::Directiva => v.extend(t[r].split(|c: char| !c.is_ascii_alphanumeric() && c != '_')),
            _ => {}
        }
    }
}
/// Como `texto::renombrar`, también en las directivas (`#define dato_4010 datos_data.m_dato_4010`).
fn cambiar(t: &str, m: &FxHashMap<&str, &str>, directivas: bool) -> String {
    let s = texto::renombrar(t, |w| m.get(w).copied());
    if !directivas { return s }
    s.split_inclusive('\n').map(|l| {
        let Some((n, r)) = l.strip_prefix("#define ").and_then(|r| r.split_once(' ')) else { return l.to_string() };
        m.get(n).map_or_else(|| l.to_string(), |x| format!("#define {x} {r}"))
    }).collect()
}

/// Pone los nombres del usuario en todo el texto. Uno que ya use otra cosa lleva detrás la dirección.
/// `params`: función -> nombre de cada parámetro.
pub fn nombrar(p: &mut Programa, inf: &mut [Informe], a: &Aplicables, params: &BTreeMap<u64, Vec<Option<String>>>) {
    let datos: BTreeMap<u64, String> = p.globales.iter().filter_map(|g| Some((g.dir, a.datos.get(&g.dir).filter(|n| **n != g.nombre)?.clone()))).collect();
    let mut u = p.unidad.take();
    // Lo que se exporta conserva su nombre: es el que usan los demás.
    let exportadas: FxHashSet<u64> = u.iter().flat_map(|u| &u.exportaciones).map(|e| e.dir).collect();
    let mut nuevos: Vec<(String, u64, &String)> = vec![];
    for (f, i) in p.funciones.iter().zip(inf.iter_mut()) {
        let Some(n) = a.nombres.get(&f.dir) else { continue };
        if f.id == "main" || exportadas.contains(&f.dir) {
            i.correcciones.push(format!("el nombre {n} no se aplica: el que tiene lo usan desde fuera"));
            continue;
        }
        i.correcciones.push(if a.ia.contains(&f.dir) { format!("nombre propuesto por la IA y aceptado por el usuario: {n}") } else { format!("nombre puesto por el usuario: {n}") });
        if *n != f.id { nuevos.push((f.id.clone(), f.dir, n)) }
    }
    nuevos.extend(p.globales.iter().filter_map(|g| Some((g.nombre.clone(), g.dir, datos.get(&g.dir)?))));
    let mut m: FxHashMap<String, String> = FxHashMap::default();
    if !nuevos.is_empty() {
        let vistas = p.funciones.par_iter().fold(FxHashSet::default, |mut v, f| { if let Some(c) = &f.c { palabras(c, &mut v) } v.insert(&f.id); v }).reduce(FxHashSet::default, |a, b| {
            let (mut a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
            a.extend(b);
            a
        });
        let mut usadas = vistas;
        palabras(&p.cabecera, &mut usadas);
        palabras(&p.datos, &mut usadas);
        usadas.extend(p.externas.iter().map(|s| s.nombre.as_str()));
        usadas.extend(params.values().flatten().flatten().map(|s| s.as_str()));
        nuevos.iter().for_each(|x| { usadas.remove(x.0.as_str()); });
        let mut dados: FxHashSet<String> = FxHashSet::default();
        for (viejo, d, n) in &nuevos {
            let mut n = n.to_string();
            while usadas.contains(n.as_str()) || !dados.insert(n.clone()) { n = format!("{n}_{d:x}") }
            m.insert(viejo.clone(), n);
        }
    }
    let m: FxHashMap<&str, &str> = m.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
    let mut us: Vec<Option<&mut m::Funcion>> = u.iter_mut().flat_map(|u| u.funciones.iter_mut().map(Some)).collect();
    us.resize_with(p.funciones.len(), || None);
    p.funciones.par_iter_mut().zip(us).for_each(|(f, u)| {
        let mut propios = m.clone();
        let ps = params.get(&f.dir);
        if let (Some(ps), Some(c)) = (ps, &f.c) {
            let mut v = FxHashSet::default();
            palabras(c, &mut v);
            let viejos: Vec<String> = (1..=ps.len()).map(|k| format!("param_{k}")).collect();
            for (k, n) in ps.iter().enumerate() {
                let Some(n) = n else { continue };
                // Ni con otra variable ni con una función que se use aquí con su nombre nuevo.
                if v.contains(n.as_str()) && !viejos.contains(n) || v.iter().any(|w| m.get(w) == Some(&n.as_str())) { continue }
                if let Some(viejo) = v.get(viejos[k].as_str()) { propios.insert(viejo, n); }
            }
            // Un nombre que sigue siendo de otro parámetro sin cambiar no se puede dar.
            let quedan: Vec<&str> = v.iter().filter(|w| !propios.contains_key(*w)).copied().collect();
            propios.retain(|_, n| !quedan.contains(n) || m.values().any(|x| x == n));
            let c2 = cambiar(c, &propios, false);
            let firma = u.as_ref().map(|u| cambiar(&u.firma, &propios, false));
            f.c = Some(c2);
            if let (Some(u), Some(x)) = (u, firma) { (u.texto, u.firma) = (f.c.clone().unwrap_or_default(), x); poner(f, Some(u), &m) } else { poner(f, None, &m) }
            return;
        }
        if m.is_empty() { return }
        f.c = f.c.as_ref().map(|c| cambiar(c, &m, false));
        if let Some(u) = u { (u.texto, u.firma) = (cambiar(&u.texto, &m, false), cambiar(&u.firma, &m, false)); poner(f, Some(u), &m) } else { poner(f, None, &m) }
    });
    if !m.is_empty() {
        (p.cabecera, p.datos) = (cambiar(&p.cabecera, &m, true), cambiar(&p.datos, &m, true));
        p.globales.iter_mut().for_each(|g| if datos.contains_key(&g.dir) && let Some(n) = m.get(g.nombre.as_str()) { g.nombre = n.to_string() });
        inf.iter_mut().zip(&p.funciones).for_each(|(i, f)| if a.nombres.contains_key(&f.dir) { i.nombre = f.nombre.clone() });
        if let Some(u) = &mut u {
            u.preludio = cambiar(&u.preludio, &m, true);
            u.datos.par_iter_mut().for_each(|d| {
                if let Some(n) = m.get(d.nombre.as_str()) { (d.nombre, d.origen_nombre) = (n.to_string(), m::OrigenNombre::Usuario) }
                (d.definicion, d.declaracion) = (cambiar(&d.definicion, &m, true), cambiar(&d.declaracion, &m, true));
            });
        }
    }
    p.unidad = u;
}
fn poner(f: &mut crate::modelo::Funcion, u: Option<&mut m::Funcion>, m: &FxHashMap<&str, &str>) {
    f.refs.iter_mut().for_each(|r| if let Some(n) = m.get(r.nombre.as_str()) { r.nombre = n.to_string() });
    let Some(n) = m.get(f.id.as_str()) else { return };
    (f.id, f.nombre) = (n.to_string(), n.to_string());
    if let Some(u) = u { (u.nombre, u.origen_nombre) = (n.to_string(), m::OrigenNombre::Usuario) }
}

/// Lo que cambia por algo que ha dicho el usuario y no se ha podido comprobar no pasa de N1.
pub fn limitar(i: &mut Informe, porque: &str) {
    i.nivel = i.nivel.min(Nivel::N1);
    i.limitaciones.push(porque.into());
}

/// La línea del C que declara la función, sin la llave: de ahí parte quien quiere corregirla.
pub fn prototipo(f: &crate::modelo::Funcion) -> Option<&str> {
    let l = f.c.as_ref()?.lines().find(|l| l.contains(&format!("{}(", f.id)) && !l.starts_with([' ', '/', '#']) && !l.ends_with(';'))?;
    Some(l.trim_end().trim_end_matches('{').trim_end())
}

/// Busca una función por su nombre, por su dirección (`0x401000`) o por su identidad (`f@401000`).
pub fn buscar(p: &Programa, t: &str) -> Option<u64> {
    let t = t.trim();
    let d = t.strip_prefix("f@").or_else(|| t.strip_prefix("0x")).and_then(|h| u64::from_str_radix(h, 16).ok());
    match d {
        Some(d) => p.funciones.iter().find(|f| f.dir == d),
        None => p.funciones.iter().find(|f| f.id == t || f.nombre == t || sanear(&f.nombre) == t),
    }.map(|f| f.dir)
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn prototipos() {
        let p = Prototipo::leer("const unsigned char * leer(struct nodo *n, unsigned long k, short int, double d[], char **v);", 64).unwrap();
        assert_eq!((p.nombre.as_str(), &p.ret), ("leer", &Tipo::Elementos(Ty::N(8))));
        let ts: Vec<_> = p.params.iter().map(|x| x.0.clone()).collect();
        assert_eq!(ts, [Tipo::Estructura("nodo".into()), Tipo::Valor(Ty::N(64)), Tipo::Valor(Ty::I(16)), Tipo::Elementos(Ty::F(64)), Tipo::Puntero]);
        assert_eq!(p.escribir("leer"), "uint8_t *leer(struct nodo *n, uint64_t k, int16_t param_3, double *d, void *v)");
        assert_eq!(Prototipo::leer("long f(void)", 32).unwrap().ret, Tipo::Valor(Ty::I(32)));
        for m in ["", "int", "int f(", "f(int)", "int f(int (*g)(int))", "int f(void x)", "int f(int a, int a)", "int f(int while)", "foo f()", "int f(...)", "struct s f()", "int f(int a b)", "unsigned double f()", "\u{1f600} f(\u{1f600})", "int f(int64_t int)"] {
            assert!(Prototipo::leer(m, 64).is_err(), "{m}");
        }
    }
    #[test]
    fn identidades() {
        for t in ["401000:1", "401000:r", "d4010", "*d4010", "v4010", "d010:2"] {
            assert_eq!(Ancla::leer(t).unwrap().texto(), t);
        }
        for t in ["", ":", "401000:0", "zz:1", "*4010", "x"] { assert!(Ancla::leer(t).is_none(), "{t}") }
    }
}
