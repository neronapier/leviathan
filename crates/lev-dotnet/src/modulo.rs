//! Módulo cargado: resolución de tokens, tipos, métodos, campos y atributos.

use crate::api::{Clase, InfoCampo, InfoMetodo, InfoTipo, Modo, api};
use crate::meta::{Meta, comprimido, t};
use crate::pe::{Pe, u16_en, u32_en, u64_en};
use crate::tipos::*;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock};

#[derive(Clone, Debug)]
pub struct RefMetodo {
    /// Tipo que lo declara, ya instanciado.
    pub decl: Tipo,
    pub nombre: Arc<str>,
    /// Firma tal como está en la definición.
    pub firma: Firma,
    pub gen_args: Vec<Tipo>,
    /// Retorno y parámetros con los genéricos sustituidos.
    pub ret: Tipo,
    pub params: Vec<Tipo>,
    pub def: u32,
}

impl RefMetodo {
    pub fn con_this(&self) -> bool {
        self.firma.con_this()
    }
    pub fn es(&self, ns: &str, tipo: &str, nombre: &str) -> bool {
        &*self.nombre == nombre && self.de(ns, tipo)
    }
    pub fn de(&self, ns: &str, tipo: &str) -> bool {
        match &self.decl {
            Tipo::N(n, _) => n.es(ns, tipo),
            p => ns == "System" && p.nombre_primitivo() == Some(tipo),
        }
    }
}

#[derive(Debug)]
pub struct RefCampo {
    pub decl: Tipo,
    pub nombre: Arc<str>,
    pub tipo: Tipo,
    pub def: u32,
}

impl PartialEq for RefCampo {
    fn eq(&self, o: &RefCampo) -> bool {
        std::ptr::eq(self, o) || (self.def == o.def && self.nombre == o.nombre && self.decl == o.decl)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ValorAttr {
    Entero(Tipo, i64),
    R4(f32),
    R8(f64),
    Cadena(Option<String>),
    Tipo(Option<Tipo>),
    Matriz(Tipo, Option<Vec<ValorAttr>>),
}

#[derive(Clone, Debug)]
pub struct Atributo {
    pub ctor: Arc<RefMetodo>,
    pub fijos: Vec<ValorAttr>,
    pub nombrados: Vec<(String, ValorAttr)>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Accesor {
    Get,
    Set,
    Add,
    Remove,
    Raise,
    Otro,
}

pub struct Modulo<'a> {
    pub pe: Pe<'a>,
    pub meta: Meta<'a>,
    noms_def: Vec<Arc<Nom>>,
    noms_ref: Vec<Arc<Nom>>,
    pub padre: Vec<u32>,
    pub hijos: Vec<Vec<u32>>,
    genericos_: HashMap<(usize, u32), Vec<u32>>,
    pub duenio_metodo: Vec<u32>,
    pub duenio_campo: Vec<u32>,
    attrs: HashMap<(usize, u32), Vec<u32>>,
    infos: Vec<OnceLock<Arc<InfoTipo>>>,
    pub constantes: HashMap<(usize, u32), u32>,
    /// Método → (accesor, tabla, fila de propiedad o evento).
    pub accesores: HashMap<u32, (Accesor, usize, u32)>,
    pub propiedades: HashMap<u32, std::ops::Range<u32>>,
    pub eventos: HashMap<u32, std::ops::Range<u32>>,
    pub semantica: HashMap<(usize, u32), Vec<(Accesor, u32)>>,
    /// Tipo → pares (cuerpo, declaración) de MethodImpl.
    pub implementaciones: HashMap<u32, Vec<u32>>,
    interfaces_vistas: OnceLock<HashSet<String>>,
    sueltos: OnceLock<HashMap<u32, (Accesor, String)>>,
    pub interfaces: HashMap<u32, Vec<u32>>,
    por_nombre: HashMap<String, u32>,
    pub rva_campo: HashMap<u32, u32>,
    extensiones: OnceLock<HashMap<Arc<str>, Vec<u32>>>,
    /// (tipo, nombre antiguo) → nombre nuevo de las propiedades y campos que un atributo cita por escrito.
    citados: HashMap<(u32, String), String>,
    expuestos: OnceLock<HashMap<u32, u32>>,
}

struct Pista<'m, 'a> {
    meta: &'m Meta<'a>,
    v: RefCell<Vec<Option<bool>>>,
}
impl Resolutor for Pista<'_, '_> {
    fn nombre_de(&self, tabla: usize, fila: u32, valor: Option<bool>) -> Option<Arc<Nom>> {
        if tabla == t::TYPEREF && valor.is_some() {
            if let Some(x) = self.v.borrow_mut().get_mut(fila as usize) {
                *x = valor;
            }
        }
        static N: OnceLock<Arc<Nom>> = OnceLock::new();
        Some(
            N.get_or_init(|| {
                Arc::new(Nom { ns: "".into(), nombre: "".into(), padre: None, def: 0, valor: None, ensamblado: "".into() })
            })
            .clone(),
        )
    }
    fn tipo_de(&self, tabla: usize, fila: u32, prof: u32) -> Tipo {
        if tabla == t::TYPESPEC && prof < 20 {
            LectorFirma::nuevo(self.meta.blob_de(tabla, fila, 0), self, prof + 1).tipo();
        }
        Tipo::Desconocido
    }
}

impl Resolutor for Modulo<'_> {
    fn nombre_de(&self, tabla: usize, fila: u32, _valor: Option<bool>) -> Option<Arc<Nom>> {
        match tabla {
            t::TYPEDEF => self.noms_def.get(fila as usize),
            t::TYPEREF => self.noms_ref.get(fila as usize),
            _ => None,
        }
        .filter(|_| fila != 0)
        .cloned()
    }
    fn tipo_de(&self, tabla: usize, fila: u32, prof: u32) -> Tipo {
        if tabla == t::TYPESPEC {
            return LectorFirma::nuevo(self.meta.blob_de(tabla, fila, 0), self, prof + 1).tipo().unwrap_or_default();
        }
        self.nombre_de(tabla, fila, None).map_or(Tipo::Desconocido, |n| normal(n, sin_args()))
    }
}

/// Varias filas pueden señalar el mismo cuerpo, firma, nombre o miembros, y así un archivo pequeño declara un contenido
/// enorme. Los compiladores comparten poco; pasado un límite, amplio respecto al tamaño del archivo, se rechaza.
fn sin_multiplicar(pe: &Pe, me: &Meta) -> Result<(), String> {
    let tope = (32u64 << 20) + 16 * me.datos.len() as u64;
    let mut n = 0u64;
    for (tb, textos, blobs) in [
        (t::TYPEDEF, &[1, 2][..], &[][..]),
        (t::TYPEREF, &[1, 2], &[]),
        (t::FIELD, &[1], &[2]),
        (t::METHOD, &[3], &[4]),
        (t::PARAM, &[2], &[]),
        (t::MEMBERREF, &[1], &[2]),
        (t::PROPERTY, &[1], &[2]),
        (t::EVENT, &[1], &[]),
        (t::GENERICPARAM, &[3], &[]),
        (t::CONSTANT, &[], &[2]),
        (t::CUSTOMATTRIBUTE, &[], &[2]),
        (t::STANDALONESIG, &[], &[0]),
        (t::TYPESPEC, &[], &[0]),
        (t::METHODSPEC, &[], &[1]),
    ] {
        for f in 1..=me.filas(tb) {
            n += textos.iter().map(|c| me.cadena(me.celda(tb, f, *c)).len() as u64).sum::<u64>();
            n += blobs.iter().map(|c| me.blob_de(tb, f, *c).len() as u64).sum::<u64>();
            if n > tope {
                break;
            }
        }
    }
    // Cada fila hija cuenta como lo poco que ocupa.
    for (tb, col, hija) in [(t::TYPEDEF, 4, t::FIELD), (t::TYPEDEF, 5, t::METHOD), (t::METHOD, 5, t::PARAM), (t::PROPERTYMAP, 1, t::PROPERTY), (t::EVENTMAP, 1, t::EVENT)] {
        n += (1..=me.filas(tb)).map(|f| me.rango(tb, f, col, hija).len() as u64 * 32).sum::<u64>();
    }
    n += (1..=me.filas(t::METHOD)).map(|f| crate::il::ocupa(pe, me.celda(t::METHOD, f, 0)) as u64).sum::<u64>();
    if n > tope {
        return Err(format!("ensamblado dañado o malicioso: sus filas comparten datos hasta declarar más de {} MiB de contenido en un archivo de {} KiB", tope >> 20, me.datos.len() >> 10));
    }
    Ok(())
}

impl<'a> Modulo<'a> {
    pub fn abrir(datos: &'a [u8]) -> Result<Modulo<'a>, String> {
        Self::abrir_con(datos, None)
    }
    /// Abre el módulo; con un plan, con los nombres ya sustituidos.
    pub fn abrir_con(datos: &'a [u8], plan: Option<crate::renombrar::Plan>) -> Result<Modulo<'a>, String> {
        let pe = match crate::formas::webcil(datos) {
            Some(p) => p?,
            None => Pe::leer(datos).map_err(|e| crate::formas::aviso(datos).unwrap_or(e))?,
        };
        let mut meta = Meta::leer(&pe)?;
        let (viejos, citados) = match plan {
            Some(p) => {
                meta.nuevos = p.nuevos;
                (p.tipos, p.miembros)
            }
            None => Default::default(),
        };
        let n_tipos = meta.filas(t::TYPEDEF);
        if n_tipos == 0 {
            return Err("el módulo no define ningún tipo".into());
        }
        sin_multiplicar(&pe, &meta)?;
        let mut m = Modulo {
            noms_def: vec![],
            noms_ref: vec![],
            padre: vec![0; n_tipos as usize + 1],
            hijos: vec![vec![]; n_tipos as usize + 1],
            genericos_: HashMap::new(),
            duenio_metodo: vec![0; meta.filas(t::METHOD) as usize + 1],
            duenio_campo: vec![0; meta.filas(t::FIELD) as usize + 1],
            attrs: HashMap::new(),
            infos: (0..=n_tipos).map(|_| OnceLock::new()).collect(),
            constantes: HashMap::new(),
            accesores: HashMap::new(),
            propiedades: HashMap::new(),
            eventos: HashMap::new(),
            semantica: HashMap::new(),
            implementaciones: HashMap::new(),
            interfaces_vistas: OnceLock::new(),
            sueltos: OnceLock::new(),
            interfaces: HashMap::new(),
            por_nombre: HashMap::new(),
            rva_campo: HashMap::new(),
            extensiones: OnceLock::new(),
            citados,
            expuestos: OnceLock::new(),
            pe,
            meta,
        };
        m.indexar();
        for (n, d) in viejos {
            m.por_nombre.entry(n).or_insert(d);
        }
        Ok(m)
    }

    fn indexar(&mut self) {
        let me = &self.meta;
        let n_tipos = me.filas(t::TYPEDEF);
        for f in 1..=me.filas(t::NESTEDCLASS) {
            let (h, p) = (me.celda(t::NESTEDCLASS, f, 0), me.celda(t::NESTEDCLASS, f, 1));
            if h != 0 && h <= n_tipos && p != 0 && p <= n_tipos && h != p {
                self.padre[h as usize] = p;
            }
        }
        // Rompe ciclos de anidamiento en metadatos corruptos.
        for i in 1..=n_tipos {
            let (mut x, mut n) = (i, 0);
            while self.padre[x as usize] != 0 {
                x = self.padre[x as usize];
                n += 1;
                if n > 64 {
                    self.padre[i as usize] = 0;
                    break;
                }
            }
        }
        for i in 1..=n_tipos {
            let p = self.padre[i as usize];
            if p != 0 {
                self.hijos[p as usize].push(i);
            }
        }
        // Nombres de TypeDef: el contenedor puede tener un índice mayor en archivos raros.
        let vacio = Arc::new(Nom { ns: "".into(), nombre: "".into(), padre: None, def: 0, valor: None, ensamblado: "".into() });
        let mut n_gen = vec![0usize; n_tipos as usize + 1];
        for f in 1..=me.filas(t::GENERICPARAM) {
            if let (t::TYPEDEF, d @ 1..) = me.codificada(t::GENERICPARAM, f, 2) {
                if let Some(x) = n_gen.get_mut(d as usize) {
                    *x += 1;
                }
            }
        }
        let mut noms: Vec<Option<Arc<Nom>>> = vec![None; n_tipos as usize + 1];
        for i in 1..=n_tipos {
            let mut cadena = vec![i];
            while self.padre[*cadena.last().unwrap() as usize] != 0 {
                cadena.push(self.padre[*cadena.last().unwrap() as usize]);
            }
            for &x in cadena.iter().rev() {
                if noms[x as usize].is_some() {
                    continue;
                }
                let p = self.padre[x as usize];
                let (bt, bf) = me.codificada(t::TYPEDEF, x, 3);
                let nb = match bt {
                    t::TYPEREF | t::TYPEDEF => (me.texto(bt, bf, 1), me.texto(bt, bf, 2)),
                    _ => ("", ""),
                };
                let propio = (me.texto(t::TYPEDEF, x, 1), me.texto(t::TYPEDEF, x, 2));
                let valor = (nb == ("ValueType", "System") && propio != ("Enum", "System")) || nb == ("Enum", "System");
                // C# escribe `N tras el nombre genérico; F# y los ofuscadores no siempre.
                let propios = n_gen[x as usize].saturating_sub(n_gen[p as usize]);
                let mut nombre = propio.0.to_string();
                if crate::tipos::aridad_nombre(&nombre) != propios {
                    nombre.truncate(crate::tipos::sin_aridad(propio.0).len());
                    if propios > 0 {
                        nombre.push_str(&format!("`{propios}"));
                    }
                }
                let nom = Nom {
                    ns: if p == 0 { propio.1.into() } else { "".into() },
                    nombre: nombre.into(),
                    padre: if p == 0 { None } else { noms[p as usize].clone() },
                    def: x,
                    valor: Some(valor),
                    ensamblado: "".into(),
                };
                noms[x as usize] = Some(Arc::new(nom));
            }
        }
        self.noms_def = noms.into_iter().map(|n| n.unwrap_or_else(|| vacio.clone())).collect();
        for (i, n) in self.noms_def.iter().enumerate().skip(1) {
            self.por_nombre.entry(n.completo()).or_insert(i as u32);
        }

        // Pistas valor/referencia repartidas por las firmas.
        let pista = Pista { meta: me, v: RefCell::new(vec![None; me.filas(t::TYPEREF) as usize + 1]) };
        for (tb, col) in [(t::FIELD, 2), (t::METHOD, 4), (t::MEMBERREF, 2), (t::STANDALONESIG, 0), (t::PROPERTY, 2), (t::METHODSPEC, 1), (t::TYPESPEC, 0)] {
            for f in 1..=me.filas(tb) {
                let b = me.blob_de(tb, f, col);
                let mut l = LectorFirma::nuevo(b, &pista, 0);
                match b.first() {
                    None => {}
                    _ if tb == t::TYPESPEC => {
                        l.tipo();
                    }
                    Some(0x06) => {
                        l.p = 1;
                        l.tipo();
                    }
                    Some(0x07 | 0x0a) => {
                        l.p = 1;
                        for _ in 0..l.num().unwrap_or(0).min(b.len() as u32) {
                            if l.tipo().is_none() {
                                break;
                            }
                        }
                    }
                    _ => {
                        l.metodo();
                    }
                }
            }
        }
        let pistas = pista.v.into_inner();
        let n_ref = me.filas(t::TYPEREF);
        let mut refs: Vec<Option<Arc<Nom>>> = vec![None; n_ref as usize + 1];
        for i in 1..=n_ref {
            let mut cadena = vec![i];
            while let (t::TYPEREF, p) = me.codificada(t::TYPEREF, *cadena.last().unwrap(), 0) {
                if p == 0 || p > n_ref || cadena.len() > 64 || refs[*cadena.last().unwrap() as usize].is_some() {
                    break;
                }
                cadena.push(p);
            }
            let mut padre: Option<Arc<Nom>> = None;
            for &x in cadena.iter().rev() {
                if let Some(n) = &refs[x as usize] {
                    padre = Some(n.clone());
                    continue;
                }
                // Un anidamiento así de hondo solo lo traen metadatos dañados: como con TypeDef, se corta.
                if padre.as_ref().is_some_and(|p| p.hondura() > 64) {
                    padre = None;
                }
                let (tb, f) = me.codificada(t::TYPEREF, x, 0);
                let (nombre, ns) = (me.texto(t::TYPEREF, x, 1), me.texto(t::TYPEREF, x, 2));
                let mut nom = Nom {
                    ns: ns.into(),
                    nombre: nombre.into(),
                    padre: padre.take(),
                    def: 0,
                    valor: pistas[x as usize],
                    ensamblado: if tb == t::ASSEMBLYREF { me.texto(tb, f, 6).into() } else { "".into() },
                };
                let completo = nom.completo();
                if tb == t::MODULE || nom.padre.as_ref().is_some_and(|p| p.def != 0) {
                    if let Some(d) = self.por_nombre.get(&completo) {
                        let n = self.noms_def[*d as usize].clone();
                        refs[x as usize] = Some(n.clone());
                        padre = Some(n);
                        continue;
                    }
                }
                if nom.valor.is_none() {
                    nom.valor = api().buscar(&completo).map(|i| matches!(i.clase, Clase::Estructura | Clase::Enum));
                }
                let n = Arc::new(nom);
                refs[x as usize] = Some(n.clone());
                padre = Some(n);
            }
        }
        self.noms_ref = refs.into_iter().map(|n| n.unwrap_or_else(|| vacio.clone())).collect();

        for i in 1..=n_tipos {
            for f in me.rango(t::TYPEDEF, i, 5, t::METHOD) {
                self.duenio_metodo[f as usize] = i;
            }
            for f in me.rango(t::TYPEDEF, i, 4, t::FIELD) {
                self.duenio_campo[f as usize] = i;
            }
        }
        for f in 1..=me.filas(t::GENERICPARAM) {
            self.genericos_.entry(me.codificada(t::GENERICPARAM, f, 2)).or_default().push(f);
        }
        for v in self.genericos_.values_mut() {
            v.sort_by_key(|f| me.celda(t::GENERICPARAM, *f, 0));
        }
        for f in 1..=me.filas(t::CUSTOMATTRIBUTE) {
            self.attrs.entry(me.codificada(t::CUSTOMATTRIBUTE, f, 0)).or_default().push(f);
        }
        for f in 1..=me.filas(t::CONSTANT) {
            self.constantes.insert(me.codificada(t::CONSTANT, f, 1), f);
        }
        for f in 1..=me.filas(t::PROPERTYMAP) {
            self.propiedades.insert(me.celda(t::PROPERTYMAP, f, 0), me.rango(t::PROPERTYMAP, f, 1, t::PROPERTY));
        }
        for f in 1..=me.filas(t::EVENTMAP) {
            self.eventos.insert(me.celda(t::EVENTMAP, f, 0), me.rango(t::EVENTMAP, f, 1, t::EVENT));
        }
        for f in 1..=me.filas(t::METHODSEMANTICS) {
            let ac = match me.celda(t::METHODSEMANTICS, f, 0) {
                1 => Accesor::Set,
                2 => Accesor::Get,
                8 => Accesor::Add,
                16 => Accesor::Remove,
                32 => Accesor::Raise,
                _ => Accesor::Otro,
            };
            let met = me.celda(t::METHODSEMANTICS, f, 1);
            let (tb, fila) = me.codificada(t::METHODSEMANTICS, f, 2);
            self.accesores.insert(met, (ac, tb, fila));
            self.semantica.entry((tb, fila)).or_default().push((ac, met));
        }
        for f in 1..=me.filas(t::METHODIMPL) {
            self.implementaciones.entry(me.celda(t::METHODIMPL, f, 0)).or_default().push(f);
        }
        for f in 1..=me.filas(t::INTERFACEIMPL) {
            self.interfaces.entry(me.celda(t::INTERFACEIMPL, f, 0)).or_default().push(f);
        }
        for f in 1..=me.filas(t::FIELDRVA) {
            self.rva_campo.insert(me.celda(t::FIELDRVA, f, 1), me.celda(t::FIELDRVA, f, 0));
        }
    }

    pub fn n_tipos(&self) -> u32 {
        self.meta.filas(t::TYPEDEF)
    }
    pub fn nombres_ref(&self) -> &[Arc<Nom>] {
        &self.noms_ref
    }
    pub fn nom_def(&self, i: u32) -> &Arc<Nom> {
        &self.noms_def[(i as usize).min(self.noms_def.len() - 1)]
    }
    pub fn def_por_nombre(&self, n: &str) -> Option<u32> {
        self.por_nombre.get(n).copied()
    }
    /// Filas de GenericParam de un tipo o método.
    pub fn genericos(&self, tabla: usize, fila: u32) -> &[u32] {
        self.genericos_.get(&(tabla, fila)).map_or(&[], |v| v)
    }
    /// El tipo tal como se ve desde dentro: con sus propios parámetros como argumentos.
    pub fn tipo_propio(&self, def: u32) -> Tipo {
        let n = self.genericos(t::TYPEDEF, def).len() as u32;
        normal(self.nom_def(def).clone(), (0..n).map(Tipo::Var).collect())
    }

    pub fn token_tipo(&self, tok: u32) -> Tipo {
        self.tipo_de((tok >> 24) as usize, tok & 0xffffff, 0)
    }

    pub fn metodos_de(&self, tipo: u32) -> std::ops::Range<u32> {
        self.meta.rango(t::TYPEDEF, tipo, 5, t::METHOD)
    }
    pub fn campos_de(&self, tipo: u32) -> std::ops::Range<u32> {
        self.meta.rango(t::TYPEDEF, tipo, 4, t::FIELD)
    }
    pub fn firma_metodo(&self, fila: u32) -> Option<Firma> {
        LectorFirma::nuevo(self.meta.blob_de(t::METHOD, fila, 4), self, 0).metodo()
    }
    pub fn tipo_campo(&self, fila: u32) -> Tipo {
        self.firma_campo(self.meta.blob_de(t::FIELD, fila, 2))
    }
    fn firma_campo(&self, b: &[u8]) -> Tipo {
        if b.first() != Some(&6) {
            return Tipo::Desconocido;
        }
        let mut l = LectorFirma::nuevo(b, self, 0);
        l.p = 1;
        l.tipo().unwrap_or_default()
    }
    pub fn firma_propiedad(&self, fila: u32) -> Option<Firma> {
        LectorFirma::nuevo(self.meta.blob_de(t::PROPERTY, fila, 2), self, 0).metodo()
    }

    /// Variables locales: tipo y si están fijadas (`pinned`).
    pub fn locales(&self, tok: u32) -> Vec<(Tipo, bool)> {
        let b = self.meta.blob_de(t::STANDALONESIG, tok & 0xffffff, 0);
        let mut v = Vec::new();
        if tok == 0 || b.first() != Some(&7) {
            return v;
        }
        let mut l = LectorFirma::nuevo(b, self, 0);
        l.p = 1;
        let n = l.num().unwrap_or(0) as usize;
        for _ in 0..n.min(b.len()) {
            let fijado = b.get(l.p) == Some(&0x45);
            match l.tipo() {
                Some(t) => v.push((t, fijado)),
                None => break,
            }
        }
        v
    }

    pub fn firma_suelta(&self, tok: u32) -> Option<Firma> {
        LectorFirma::nuevo(self.meta.blob_de(t::STANDALONESIG, tok & 0xffffff, 0), self, 0).metodo()
    }

    pub fn ref_metodo_def(&self, fila: u32, decl: Tipo, gen_args: Vec<Tipo>) -> Option<RefMetodo> {
        let firma = self.firma_metodo(fila)?;
        let s = firma.sustituir(decl.args(), &gen_args);
        Some(RefMetodo { decl, nombre: self.meta.texto(t::METHOD, fila, 3).into(), firma, gen_args, ret: s.ret, params: s.params, def: fila })
    }

    pub fn metodo(&self, tok: u32) -> Option<RefMetodo> {
        self.metodo_(tok, vec![])
    }

    fn metodo_(&self, tok: u32, gen_args: Vec<Tipo>) -> Option<RefMetodo> {
        let fila = tok & 0xffffff;
        match (tok >> 24) as usize {
            t::METHOD => {
                let d = *self.duenio_metodo.get(fila as usize)?;
                if fila == 0 {
                    return None;
                }
                self.ref_metodo_def(fila, self.tipo_propio(d), gen_args)
            }
            t::MEMBERREF => {
                let (tb, f) = self.meta.codificada(t::MEMBERREF, fila, 0);
                let nombre: Arc<str> = self.meta.texto(t::MEMBERREF, fila, 1).into();
                let firma = LectorFirma::nuevo(self.meta.blob_de(t::MEMBERREF, fila, 2), self, 0).metodo()?;
                let decl = match tb {
                    t::METHOD => {
                        let mut r = self.metodo_((t::METHOD as u32) << 24 | f, gen_args)?;
                        r.params = firma.params.clone();
                        r.firma = firma;
                        return Some(r);
                    }
                    t::MODULEREF => self.tipo_propio(1),
                    _ => self.tipo_de(tb, f, 0),
                };
                let mut def = 0;
                let d = decl.nom().map(|n| n.def).or_else(|| self.def_primitivo(&decl)).unwrap_or(0);
                if d != 0 {
                    def = self
                        .metodos_de(d)
                        .find(|m| self.meta.texto(t::METHOD, *m, 3) == &*nombre && self.firma_metodo(*m).is_some_and(|x| iguales(&x, &firma)))
                        .unwrap_or(0);
                }
                let s = firma.sustituir(decl.args(), &gen_args);
                Some(RefMetodo { decl, nombre, firma, gen_args, ret: s.ret, params: s.params, def })
            }
            t::METHODSPEC => {
                let (tb, f) = self.meta.codificada(t::METHODSPEC, fila, 0);
                if tb != t::METHOD && tb != t::MEMBERREF {
                    return None;
                }
                let b = self.meta.blob_de(t::METHODSPEC, fila, 1);
                let mut l = LectorFirma::nuevo(b, self, 0);
                l.p = 1;
                let n = l.num()? as usize;
                let mut a = Vec::new();
                for _ in 0..n.min(b.len()) {
                    a.push(l.tipo()?);
                }
                self.metodo_((tb as u32) << 24 | f, a)
            }
            _ => None,
        }
    }

    fn def_primitivo(&self, p: &Tipo) -> Option<u32> {
        let n = p.nombre_primitivo()?;
        self.por_nombre.get(&format!("System.{n}")).copied()
    }

    pub fn campo(&self, tok: u32) -> Option<RefCampo> {
        let fila = tok & 0xffffff;
        match (tok >> 24) as usize {
            t::FIELD => {
                let d = *self.duenio_campo.get(fila as usize)?;
                if d == 0 {
                    return None;
                }
                Some(RefCampo {
                    decl: self.tipo_propio(d),
                    nombre: self.meta.texto(t::FIELD, fila, 1).into(),
                    tipo: self.tipo_campo(fila),
                    def: fila,
                })
            }
            t::MEMBERREF => {
                let (tb, f) = self.meta.codificada(t::MEMBERREF, fila, 0);
                let decl = self.tipo_de(tb, f, 0);
                let nombre: Arc<str> = self.meta.texto(t::MEMBERREF, fila, 1).into();
                let b = self.meta.blob_de(t::MEMBERREF, fila, 2);
                if b.first() != Some(&6) {
                    return None;
                }
                let tipo = self.firma_campo(b).sustituir(decl.args(), &[]);
                let d = decl.nom().map_or(0, |n| n.def);
                let def = if d == 0 { 0 } else { self.campos_de(d).find(|c| self.meta.texto(t::FIELD, *c, 1) == &*nombre).unwrap_or(0) };
                Some(RefCampo { decl, nombre, tipo, def })
            }
            _ => None,
        }
    }

    // ---- Descripción de tipos ----

    pub fn info(&self, ti: &Tipo) -> Option<Arc<InfoTipo>> {
        match ti {
            Tipo::N(n, _) => self.info_nom(n),
            Tipo::Mod(_, _, x) => self.info(x),
            _ => {
                let n = ti.nombre_primitivo()?;
                match self.def_primitivo(ti) {
                    Some(d) => Some(self.info_def(d)),
                    None => api().buscar(&format!("System.{n}")),
                }
            }
        }
    }
    pub fn info_nom(&self, n: &Nom) -> Option<Arc<InfoTipo>> {
        if n.def != 0 { Some(self.info_def(n.def)) } else { api().buscar(&n.completo()) }
    }

    pub fn info_def(&self, d: u32) -> Arc<InfoTipo> {
        let d = d.min(self.n_tipos());
        self.infos[d as usize].get_or_init(|| Arc::new(self.calcular_info(d))).clone()
    }

    fn calcular_info(&self, d: u32) -> InfoTipo {
        let me = &self.meta;
        let banderas = me.celda(t::TYPEDEF, d, 0);
        let (bt, bf) = me.codificada(t::TYPEDEF, d, 3);
        let base = (bf != 0).then(|| self.tipo_de(bt, bf, 0));
        let nb = base.as_ref().and_then(|b| b.nom()).map(|n| if &*n.ns == "System" { n.nombre.to_string() } else { String::new() });
        let nom = self.nom_def(d).clone();
        let clase = if banderas & 0x20 != 0 {
            Clase::Interfaz
        } else {
            match nb.as_deref() {
                Some("Enum") => Clase::Enum,
                Some("ValueType") if !nom.es("System", "Enum") => Clase::Estructura,
                Some("MulticastDelegate") => Clase::Delegado,
                _ => Clase::Clase,
            }
        };
        let mut subyacente = Tipo::Desconocido;
        let mut valores = Vec::new();
        let mut campos = Vec::new();
        for f in self.campos_de(d) {
            let fl = me.celda(t::FIELD, f, 0);
            let nombre: Arc<str> = me.texto(t::FIELD, f, 1).into();
            if clase == Clase::Enum {
                if fl & 0x10 == 0 {
                    subyacente = self.tipo_campo(f);
                } else if let Some(c) = self.constantes.get(&(t::FIELD, f)) {
                    if let ValorAttr::Entero(_, v) = self.constante(*c) {
                        valores.push((nombre.clone(), v));
                    }
                }
            }
            campos.push(InfoCampo { nombre, tipo: self.tipo_campo(f), estatico: fl & 0x10 != 0 });
        }
        let mut metodos: HashMap<Arc<str>, Vec<InfoMetodo>> = HashMap::new();
        for f in self.metodos_de(d) {
            let Some(firma) = self.firma_metodo(f) else { continue };
            let nombre: Arc<str> = me.texto(t::METHOD, f, 3).into();
            let fl = me.celda(t::METHOD, f, 2);
            let (modos, opcionales) = self.modos_def(f, &firma);
            metodos.entry(nombre.clone()).or_default().push(InfoMetodo {
                nombre,
                modos,
                opcionales,
                extension: fl & 0x10 != 0 && self.tiene_attr(t::METHOD, f, "ExtensionAttribute"),
                especial: fl & 0x800 != 0,
                virtual_: fl & 0x40 != 0,
                fila: f,
                firma,
            });
        }
        InfoTipo {
            clase,
            n_gen: self.genericos(t::TYPEDEF, d).len() as u32,
            estatica: banderas & 0x180 == 0x180,
            sellada: banderas & 0x100 != 0,
            banderas: self.tiene_attr(t::TYPEDEF, d, "FlagsAttribute"),
            por_ref: self.tiene_attr(t::TYPEDEF, d, "IsByRefLikeAttribute"),
            base,
            interfaces: self
                .interfaces
                .get(&d)
                .map(|v| {
                    v.iter()
                        .map(|f| {
                            let (a, b) = me.codificada(t::INTERFACEIMPL, *f, 1);
                            self.tipo_de(a, b, 0)
                        })
                        .collect()
                })
                .unwrap_or_default(),
            subyacente,
            valores,
            metodos,
            campos,
            nom,
        }
    }

    /// Filas de Param por posición (0 = retorno).
    pub fn filas_param(&self, metodo: u32, n: usize) -> Vec<u32> {
        let mut v = vec![0; n + 1];
        for p in self.meta.rango(t::METHOD, metodo, 5, t::PARAM) {
            if let Some(x) = v.get_mut(self.meta.celda(t::PARAM, p, 1) as usize) {
                *x = p;
            }
        }
        v
    }

    /// Fila METHODIMPL por la que `f` implementa explícitamente un método de interfaz, y ese método.
    fn implementa(&self, f: u32) -> Option<RefMetodo> {
        // Con nombre corriente es un miembro más, al que la interfaz se asocia aparte (`puentes`).
        if !self.meta.texto(t::METHOD, f, 3).contains('.') {
            return None;
        }
        for i in self.implementaciones.get(&self.duenio_metodo[f as usize])? {
            if self.meta.codificada(t::METHODIMPL, *i, 1) == (t::METHOD, f) {
                let (tb, x) = self.meta.codificada(t::METHODIMPL, *i, 2);
                let r = self.metodo((tb as u32) << 24 | x)?;
                if self.info(&r.decl).is_none_or(|i| i.clase == Clase::Interfaz) {
                    return Some(r);
                }
            }
        }
        None
    }
    /// Implementaciones que C# no deduce del nombre: (cuerpo, método de la interfaz). VB asocia miembros de nombre o
    /// acceso distinto, y un mismo cuerpo puede servir a varios.
    pub fn puentes(&self, d: u32) -> Vec<(u32, RefMetodo)> {
        let mut v = Vec::new();
        for i in self.implementaciones.get(&d).into_iter().flatten() {
            let (t::METHOD, f) = self.meta.codificada(t::METHODIMPL, *i, 1) else { continue };
            let (tb, x) = self.meta.codificada(t::METHODIMPL, *i, 2);
            let Some(r) = self.metodo((tb as u32) << 24 | x) else { continue };
            if self.duenio_metodo.get(f as usize) != Some(&d) {
                continue;
            }
            let es = self.info(&r.decl).map_or_else(|| self.info_def(d).interfaces.contains(&r.decl), |i| i.clase == Clase::Interfaz);
            if !es {
                continue;
            }
            let n = self.meta.texto(t::METHOD, f, 3);
            let publico = self.meta.celda(t::METHOD, f, 2) & 7 == 6;
            // C# ya lo asocia por su nombre, o es la implementación explícita que se escribe tal cual.
            if publico && n == &*r.nombre || self.implementa(f).is_some_and(|p| p.decl == r.decl && p.nombre == r.nombre) {
                continue;
            }
            v.push((f, r));
        }
        v
    }

    /// Interfaz que implementa explícitamente un método, y el nombre del miembro.
    pub fn explicita(&self, f: u32) -> Option<(Tipo, String)> {
        self.implementa(f).map(|r| (r.decl.clone(), r.nombre.to_string()))
    }
    /// Definición, en este módulo, del método de interfaz que implementa.
    pub fn metodo_explicito(&self, f: u32) -> Option<u32> {
        self.implementa(f).map(|r| r.def).filter(|d| *d != 0)
    }

    pub fn modos_def(&self, f: u32, firma: &Firma) -> (Vec<Modo>, u32) {
        let filas = self.filas_param(f, firma.params.len());
        let mut opc = 0;
        let v = firma
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let fila = filas[i + 1];
                let fl = self.meta.celda(t::PARAM, fila, 0);
                if fl & 0x10 != 0 {
                    opc += 1;
                }
                if p.pelado().es_ref() {
                    if self.tiene_attr(t::PARAM, fila, "RequiresLocationAttribute") {
                        Modo::RefLectura
                    } else if self.tiene_attr(t::PARAM, fila, "IsReadOnlyAttribute") {
                        Modo::In
                    } else if fl & 3 == 2 {
                        Modo::Out
                    } else {
                        Modo::Ref
                    }
                } else if i + 1 == firma.params.len()
                    && (self.tiene_attr(t::PARAM, fila, "ParamArrayAttribute") || self.tiene_attr(t::PARAM, fila, "ParamCollectionAttribute"))
                {
                    Modo::Params
                } else {
                    Modo::Normal
                }
            })
            .collect();
        (v, opc)
    }

    /// Descripción del método en su tipo, si se conoce.
    pub fn info_metodo(&self, m: &RefMetodo) -> Option<InfoMetodo> {
        // Función local ya separada de su tipo.
        if m.decl == Tipo::Nulo && m.def != 0 {
            let i = self.info_def(self.duenio_metodo[m.def as usize]);
            return i.metodos.get(self.meta.texto(t::METHOD, m.def, 3))?.iter().find(|x| x.fila == m.def).cloned();
        }
        let i = self.info(&m.decl)?;
        let v = i.metodos.get(&m.nombre)?;
        v.iter().find(|x| if m.def != 0 { x.fila == m.def } else { iguales(&x.firma, &m.firma) }).cloned()
    }

    pub fn es_enum(&self, ti: &Tipo) -> Option<bool> {
        match ti {
            Tipo::N(n, _) => {
                if n.valor == Some(false) {
                    return Some(false);
                }
                self.info(ti).map(|i| i.clase == Clase::Enum)
            }
            _ => Some(false),
        }
    }
    /// Tipo entero que hay detrás de un enumerado (o el mismo tipo si no lo es).
    pub fn subyacente(&self, ti: &Tipo) -> Tipo {
        match ti {
            Tipo::N(n, _) if n.valor != Some(false) => match self.info(ti) {
                Some(i) if i.clase == Clase::Enum => i.subyacente.clone(),
                _ => ti.clone(),
            },
            Tipo::Mod(_, _, x) => self.subyacente(x),
            _ => ti.clone(),
        }
    }
    /// ¿Es un tipo por valor? `None` si depende de un parámetro genérico o no se sabe.
    pub fn es_valor(&self, ti: &Tipo) -> Option<bool> {
        match ti {
            Tipo::N(n, _) => n.valor.or_else(|| self.info(ti).map(|i| matches!(i.clase, Clase::Estructura | Clase::Enum))),
            Tipo::Mod(_, _, x) => self.es_valor(x),
            Tipo::Cadena | Tipo::Objeto | Tipo::Mat(..) | Tipo::Nulo => Some(false),
            Tipo::Var(_) | Tipo::MVar(_) | Tipo::Desconocido => None,
            _ => Some(true),
        }
    }

    /// Tipos base e interfaces inmediatos, ya instanciados.
    pub fn supertipos(&self, ti: &Tipo) -> Option<Vec<Tipo>> {
        if let Tipo::Mat(e, 0) = ti {
            let n = |ns: &str, x: &str| Nom { ns: ns.into(), nombre: x.into(), padre: None, def: 0, valor: Some(false), ensamblado: "".into() };
            let g = "System.Collections.Generic";
            let mut v: Vec<Tipo> = ["IList`1", "IReadOnlyList`1"]
                .iter()
                .map(|x| Tipo::N(Arc::new(n(g, x)), Arc::from(vec![(**e).clone()])))
                .collect();
            v.push(Tipo::N(Arc::new(n("System", "Array")), sin_args()));
            return Some(v);
        }
        let i = self.info(ti)?;
        let a = ti.args();
        let mut v: Vec<Tipo> = i.base.iter().chain(&i.interfaces).map(|x| x.sustituir(a, &[])).collect();
        if i.clase == Clase::Interfaz {
            v.push(Tipo::Objeto);
        }
        Some(v)
    }

    /// Al buscar en `de` un miembro que declara `decl`, su antepasado, ¿se topa antes con otro que lo tapa?
    /// `tapa` decide si un tipo intermedio lo hace.
    pub fn tapado(&self, de: &Tipo, decl: &Tipo, tapa: &dyn Fn(&InfoTipo, &[Tipo]) -> bool) -> bool {
        let mismo = |x: &Tipo| *x == *decl || matches!((x.nom(), decl.nom()), (Some(a), Some(b)) if a == b);
        let mut x = de.clone();
        let mut visto = false;
        for _ in 0..60 {
            if mismo(&x) {
                return visto;
            }
            let Some(i) = self.info(&x) else { return false };
            visto = visto || tapa(&i, x.args());
            let Some(z) = &i.base else { return false };
            x = z.sustituir(x.args(), &[]);
        }
        false
    }
    /// ¿Declara el tipo un campo, propiedad, evento o método con ese nombre?
    pub fn declara(i: &InfoTipo, n: &str) -> bool {
        i.campos.iter().any(|c| &*c.nombre == n) || i.metodos.contains_key(n) || ["get_", "set_", "add_"].iter().any(|p| i.metodos.contains_key(format!("{p}{n}").as_str()))
    }
    /// ¿Es `c` una redefinición (`override`)? C# no la cuenta como miembro del tipo que la contiene. En los tipos
    /// de la BCL solo se sabe comparando con el método `m` al que se llama.
    pub fn redefine(&self, c: &crate::api::InfoMetodo, args: &[Tipo], m: &RefMetodo) -> bool {
        if c.fila != 0 {
            return c.virtual_ && self.meta.celda(t::METHOD, c.fila, 2) & 0x100 == 0;
        }
        c.virtual_ && c.firma.params.len() == m.params.len() && c.firma.params.iter().zip(&m.params).all(|(a, b)| igual_tipo(&a.sustituir(args, &m.gen_args), b))
    }

    /// Método de una clase base que redefine `f`, virtual y sin ranura propia. `Err(true)`: seguro que no lo hay;
    /// `Err(false)`: algún antepasado no se conoce.
    pub fn redefinido(&self, f: u32) -> Result<InfoMetodo, bool> {
        let d = self.duenio_metodo[f as usize];
        let nombre = self.meta.texto(t::METHOD, f, 3);
        let Some(firma) = self.firma_metodo(f) else { return Err(false) };
        let mut x = self.info_def(d).base.clone();
        for _ in 0..200 {
            let Some(b) = x else { return Err(true) };
            let Some(i) = self.info(&b) else { return Err(false) };
            if let Some(y) = i.metodos.get(nombre).and_then(|v| v.iter().find(|y| y.virtual_ && misma_forma(&firma, &y.firma, b.args()))) {
                return Ok(y.clone());
            }
            x = i.base.as_ref().map(|z| z.sustituir(b.args(), &[]));
        }
        Err(false)
    }

    /// Acceso que necesitan los tipos del módulo por los miembros que los mencionan. Solo en ensamblados ofuscados: en
    /// los demás lo garantiza el compilador.
    pub fn expuestos(&self) -> &HashMap<u32, u32> {
        self.expuestos.get_or_init(|| {
            let mut r: HashMap<u32, u32> = HashMap::new();
            if self.meta.nuevos.is_empty() {
                return r;
            }
            let me = &self.meta;
            let mut cola: Vec<(Tipo, bool)> = Vec::new();
            for f in 1..=me.filas(t::METHOD) {
                let a = me.celda(t::METHOD, f, 2) & 7;
                if let Some(s) = self.firma_metodo(f).filter(|_| a >= 3) {
                    cola.extend(s.params.into_iter().chain([s.ret]).map(|x| (x, a > 3)));
                }
            }
            for f in 1..=me.filas(t::FIELD) {
                let a = me.celda(t::FIELD, f, 0) & 7;
                if a >= 3 {
                    cola.push((self.tipo_campo(f), a > 3));
                }
            }
            for d in 1..=self.n_tipos() {
                let a = me.celda(t::TYPEDEF, d, 0) & 7;
                if a != 3 {
                    let i = self.info_def(d);
                    cola.extend(i.base.iter().chain(&i.interfaces).map(|x| (x.clone(), !matches!(a, 0 | 5))));
                }
            }
            while let Some((x, publico)) = cola.pop() {
                let mut defs = Vec::new();
                x.alguno(&mut |y| {
                    let mut n = y.nom();
                    while let Some(z) = n {
                        if z.def != 0 {
                            defs.push(z.def);
                        }
                        n = z.padre.as_ref();
                    }
                    false
                });
                for d in defs {
                    let ya = r.get(&d).copied().unwrap_or(me.celda(t::TYPEDEF, d, 0) & 7);
                    let raiz = self.padre[d as usize] == 0;
                    let nuevo = match (publico, ya) {
                        (true, 0) => 1,
                        (true, 3..=7) if !raiz => 2,
                        (false, 3 | 6) => 5,
                        _ => continue,
                    };
                    r.insert(d, nuevo);
                    let i = self.info_def(d);
                    cola.extend(i.base.iter().chain(&i.interfaces).map(|x| (x.clone(), publico)));
                }
            }
            r
        })
    }

    /// Accesores sin propiedad ni evento en los metadatos (F# en sus clases generadas, ofuscadores que borran esas
    /// tablas) que C# solo admite escritos como tales, porque redefinen o implementan los de otro tipo.
    pub fn sueltos(&self) -> &HashMap<u32, (Accesor, String)> {
        self.sueltos.get_or_init(|| {
            let mut r = HashMap::new();
            for f in 1..=self.meta.filas(t::METHOD) {
                let n = self.meta.texto(t::METHOD, f, 3);
                let corto = n.rsplit('.').next().unwrap_or(n);
                let Some((ac, resto)) = [("get_", Accesor::Get), ("set_", Accesor::Set), ("add_", Accesor::Add), ("remove_", Accesor::Remove)].iter().find_map(|(p, a)| corto.strip_prefix(p).map(|x| (*a, x))) else { continue };
                let fl = self.meta.celda(t::METHOD, f, 2);
                if resto.is_empty() || fl & 0x40 == 0 || self.accesores.contains_key(&f) {
                    continue;
                }
                let Some(firma) = self.firma_metodo(f) else { continue };
                let np = firma.params.len();
                let bien = match ac {
                    Accesor::Get => *firma.ret.pelado() != Tipo::Void,
                    Accesor::Set => np > 0 && *firma.ret.pelado() == Tipo::Void,
                    _ => np == 1 && *firma.ret.pelado() == Tipo::Void,
                };
                if firma.n_gen != 0 || !bien {
                    continue;
                }
                let es = |i: &InfoMetodo| if i.fila != 0 { self.accesores.contains_key(&i.fila) } else { i.especial };
                let si = if let Some(r) = self.implementa(f) {
                    if r.def != 0 { self.accesores.contains_key(&r.def) } else { self.info_metodo(&r).is_none_or(|i| i.especial) }
                } else if n.contains('.') {
                    false
                } else {
                    let base = fl & 0x100 == 0 && match self.redefinido(f) {
                        // Si la base también está suelta, se decide igual al llegar a ella.
                        Ok(i) => es(&i) || r.contains_key(&i.fila),
                        Err(seguro) => !seguro,
                    };
                    base || fl & 7 == 6 && self.implicita(f, &firma).map_or_else(|seguro| !seguro, |i| es(&i))
                };
                if si {
                    r.insert(f, (ac, resto.to_string()));
                }
            }
            r
        })
    }

    /// Método de interfaz que implementa `f` por su nombre; si no lo hay, si es seguro.
    fn implicita(&self, f: u32, firma: &Firma) -> Result<InfoMetodo, bool> {
        let nombre = self.meta.texto(t::METHOD, f, 3);
        let mut cola = self.info_def(self.duenio_metodo[f as usize]).interfaces.clone();
        let mut i = 0;
        let mut seguro = true;
        while i < cola.len() && i < 500 {
            let x = cola[i].clone();
            i += 1;
            let Some(inf) = self.info(&x) else {
                seguro = false;
                continue;
            };
            if let Some(y) = inf.metodos.get(nombre).and_then(|v| v.iter().find(|y| misma_forma(firma, &y.firma, x.args()))) {
                return Ok(y.clone());
            }
            cola.extend(inf.interfaces.iter().map(|z| z.sustituir(x.args(), &[])));
        }
        Err(seguro)
    }

    /// ¿Se sabe por sus restricciones que el parámetro genérico es un tipo por referencia?
    pub fn var_de_clase(&self, metodo: u32, ti: &Tipo) -> bool {
        let g = match ti {
            Tipo::MVar(i) => self.genericos(t::METHOD, metodo).get(*i as usize),
            Tipo::Var(i) => self.duenio_metodo.get(metodo as usize).and_then(|d| self.genericos(t::TYPEDEF, *d).get(*i as usize)),
            _ => None,
        };
        let Some(g) = g.copied() else { return false };
        self.meta.celda(t::GENERICPARAM, g, 1) & 4 != 0
            || (1..=self.meta.filas(t::GENERICPARAMCONSTRAINT)).filter(|c| self.meta.celda(t::GENERICPARAMCONSTRAINT, *c, 0) == g).any(|c| {
                let (a, b) = self.meta.codificada(t::GENERICPARAMCONSTRAINT, c, 1);
                let r = self.tipo_de(a, b, 0);
                !matches!(r, Tipo::Var(_) | Tipo::MVar(_)) && !r.es("System", "ValueType") && !r.es("System", "Enum") && self.es_valor(&r) != Some(true) && self.info(&r).is_some_and(|i| i.clase == Clase::Clase)
            })
    }

    /// ¿Es una interfaz? Si la dependencia no se conoce, lo es cuando algún tipo del módulo la implementa.
    pub fn es_interfaz(&self, t: &Tipo) -> bool {
        match (self.info(t), t.nom()) {
            (Some(i), _) => i.clase == Clase::Interfaz,
            (None, Some(n)) => self
                .interfaces_vistas
                .get_or_init(|| {
                    (1..=self.meta.filas(t::INTERFACEIMPL))
                        .filter_map(|f| {
                            let (a, b) = self.meta.codificada(t::INTERFACEIMPL, f, 1);
                            self.tipo_de(a, b, 0).nom().map(|n| n.completo())
                        })
                        .collect()
                })
                .contains(&n.completo()),
            _ => false,
        }
    }

    /// ¿Hay conversión implícita de referencia o de boxing de `a` a `b`? `None` si no se puede saber.
    pub fn es_subtipo(&self, a: &Tipo, b: &Tipo) -> Option<bool> {
        if a == b || *b == Tipo::Objeto {
            return Some(true);
        }
        if *a == Tipo::Objeto {
            return Some(false);
        }
        if let (Tipo::Mat(x, r), Tipo::Mat(y, s)) = (a, b) {
            if r != s {
                return Some(false);
            }
            return if self.es_valor(x) == Some(false) { self.es_subtipo(x, y) } else { Some(false) };
        }
        let mut cola = vec![a.clone()];
        let mut i = 0;
        let mut duda = false;
        while i < cola.len() && i < 200 {
            let x = cola[i].clone();
            i += 1;
            if x == *b {
                return Some(true);
            }
            if let (Tipo::N(p, pa), Tipo::N(q, qa)) = (&x, b) {
                if p == q && pa.len() == qa.len() && self.variante(p, pa, qa) {
                    return Some(true);
                }
            }
            match self.supertipos(&x) {
                Some(v) => {
                    for s in v {
                        if !cola.contains(&s) {
                            cola.push(s);
                        }
                    }
                }
                None => duda = true,
            }
        }
        if duda { None } else { Some(false) }
    }

    /// Covarianza y contravarianza de las interfaces y delegados corrientes.
    fn variante(&self, n: &Nom, a: &[Tipo], b: &[Tipo]) -> bool {
        const CO: [&str; 8] = ["IEnumerable`1", "IEnumerator`1", "IReadOnlyList`1", "IReadOnlyCollection`1", "IQueryable`1", "IOrderedEnumerable`1", "IGrouping`2", "IAsyncEnumerable`1"];
        CO.contains(&&*n.nombre)
            && n.def == 0
            && a.iter().zip(b).all(|(x, y)| x == y || (self.es_valor(x) == Some(false) && self.es_subtipo(x, y) == Some(true)))
    }

    /// Clases del módulo que declaran un método de extensión con ese nombre.
    pub fn extensiones(&self, nombre: &str) -> &[u32] {
        let e = self.extensiones.get_or_init(|| {
            let mut r: HashMap<Arc<str>, Vec<u32>> = HashMap::new();
            for d in 1..=self.n_tipos() {
                if self.tiene_attr(t::TYPEDEF, d, "ExtensionAttribute") {
                    for f in self.metodos_de(d) {
                        if self.tiene_attr(t::METHOD, f, "ExtensionAttribute") {
                            let v = r.entry(self.meta.texto(t::METHOD, f, 3).into()).or_default();
                            if v.last() != Some(&d) {
                                v.push(d);
                            }
                        }
                    }
                }
            }
            r
        });
        e.get(nombre).map_or(&[], |v| v)
    }

    // ---- Atributos ----

    pub fn filas_attr(&self, tabla: usize, fila: u32) -> &[u32] {
        self.attrs.get(&(tabla, fila)).map_or(&[], |v| v)
    }
    /// Nombre (sin espacio) del tipo de un atributo.
    pub fn nombre_attr(&self, ca: u32) -> (&str, &str) {
        let me = &self.meta;
        let (tb, f) = me.codificada(t::CUSTOMATTRIBUTE, ca, 1);
        let (tt, tf) = match tb {
            t::METHOD => (t::TYPEDEF, self.duenio_metodo.get(f as usize).copied().unwrap_or(0)),
            t::MEMBERREF => me.codificada(t::MEMBERREF, f, 0),
            _ => return ("", ""),
        };
        match tt {
            t::TYPEDEF | t::TYPEREF => (me.texto(tt, tf, 2), me.texto(tt, tf, 1)),
            _ => ("", ""),
        }
    }
    pub fn tiene_attr(&self, tabla: usize, fila: u32, nombre: &str) -> bool {
        fila != 0 && self.filas_attr(tabla, fila).iter().any(|f| self.nombre_attr(*f).1 == nombre)
    }
    pub fn attr(&self, tabla: usize, fila: u32, nombre: &str) -> Option<Atributo> {
        let f = self.filas_attr(tabla, fila).iter().find(|f| self.nombre_attr(**f).1 == nombre)?;
        self.leer_attr(*f)
    }

    pub fn leer_attr(&self, ca: u32) -> Option<Atributo> {
        let (tb, f) = self.meta.codificada(t::CUSTOMATTRIBUTE, ca, 1);
        let ctor = Arc::new(self.metodo((tb as u32) << 24 | f)?);
        let b = self.meta.blob_de(t::CUSTOMATTRIBUTE, ca, 2);
        let mut r = Atributo { ctor, fijos: vec![], nombrados: vec![] };
        if b.is_empty() && r.ctor.params.is_empty() {
            return Some(r);
        }
        if u16_en(b, 0) != Some(1) {
            return None;
        }
        let mut p = 2;
        for ti in r.ctor.params.clone() {
            r.fijos.push(self.valor_attr(b, &mut p, &ti, 0)?);
        }
        let n = u16_en(b, p).unwrap_or(0);
        p += 2;
        for _ in 0..n {
            p += 1; // 0x53 campo, 0x54 propiedad: en C# se escriben igual.
            let ti = self.tipo_attr(b, &mut p, 0)?;
            let mut nombre = cadena_ser(b, &mut p)??;
            if !self.citados.is_empty() {
                let mut d = r.ctor.decl.nom().map_or(0, |n| n.def);
                for _ in 0..64 {
                    if let Some(n) = self.citados.get(&(d, nombre.clone())) {
                        nombre = n.clone();
                        break;
                    }
                    d = self.info_def(d).base.as_ref().and_then(|b| b.nom()).map_or(0, |n| n.def);
                    if d == 0 {
                        break;
                    }
                }
            }
            r.nombrados.push((nombre, self.valor_attr(b, &mut p, &ti, 0)?));
        }
        Some(r)
    }

    fn tipo_attr(&self, b: &[u8], p: &mut usize, prof: u32) -> Option<Tipo> {
        let c = *b.get(*p)?;
        *p += 1;
        Some(match c {
            0x02..=0x0e => LectorFirma::nuevo(&[c], self, 0).tipo()?,
            0x1d if prof < 8 => Tipo::Mat(Arc::new(self.tipo_attr(b, p, prof + 1)?), 0),
            0x50 => tipo_system("Type"),
            0x51 => Tipo::Objeto,
            0x55 => self.tipo_por_texto(&cadena_ser(b, p)??)?,
            _ => return None,
        })
    }

    fn valor_attr(&self, b: &[u8], p: &mut usize, ti: &Tipo, prof: u32) -> Option<ValorAttr> {
        if prof > 8 {
            return None;
        }
        let ti = ti.pelado();
        let q = *p;
        match ti {
            Tipo::Cadena => return Some(ValorAttr::Cadena(cadena_ser(b, p)?)),
            Tipo::Objeto => {
                let i = self.tipo_attr(b, p, 0)?;
                return self.valor_attr(b, p, &i, prof + 1);
            }
            Tipo::Mat(e, 0) => {
                let n = u32_en(b, q)?;
                *p += 4;
                if n == u32::MAX {
                    return Some(ValorAttr::Matriz((**e).clone(), None));
                }
                let mut v = Vec::new();
                for _ in 0..n {
                    v.push(self.valor_attr(b, p, e, prof + 1)?);
                }
                return Some(ValorAttr::Matriz((**e).clone(), Some(v)));
            }
            Tipo::R4 => {
                *p += 4;
                return Some(ValorAttr::R4(f32::from_bits(u32_en(b, q)?)));
            }
            Tipo::R8 => {
                *p += 8;
                return Some(ValorAttr::R8(f64::from_bits(u64_en(b, q)?)));
            }
            _ if ti.es("System", "Type") => {
                let s = cadena_ser(b, p)?;
                return Some(ValorAttr::Tipo(match s {
                    None => None,
                    Some(s) => Some(self.tipo_por_texto(&s)?),
                }));
            }
            _ => {}
        }
        let mut s = self.subyacente(ti);
        if s.tam().is_none() {
            s = Tipo::I4; // Enumerado externo desconocido: casi siempre int.
        }
        let (v, n) = entero_en(b, q, &s)?;
        *p += n;
        Some(ValorAttr::Entero(ti.clone(), v))
    }

    pub fn constante(&self, fila: u32) -> ValorAttr {
        let b = self.meta.blob_de(t::CONSTANT, fila, 2);
        let c = self.meta.celda(t::CONSTANT, fila, 0) as u8;
        match c {
            0x0c => ValorAttr::R4(f32::from_bits(u32_en(b, 0).unwrap_or(0))),
            0x0d => ValorAttr::R8(f64::from_bits(u64_en(b, 0).unwrap_or(0))),
            0x0e => ValorAttr::Cadena(Some(String::from_utf16_lossy(
                &b.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect::<Vec<_>>(),
            ))),
            0x12 => ValorAttr::Cadena(None),
            _ => {
                let ti = LectorFirma::nuevo(&[c], self, 0).tipo().unwrap_or(Tipo::I4);
                let v = entero_en(b, 0, &ti).map_or(0, |x| x.0);
                ValorAttr::Entero(ti, v)
            }
        }
    }
    /// Cadena constante sin pérdida (puede tener sustitutos sueltos).
    pub fn constante_utf16(&self, fila: u32) -> Vec<u16> {
        self.meta.blob_de(t::CONSTANT, fila, 2).chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect()
    }

    /// Tipo a partir de un nombre de reflexión («Espacio.Tipo+Anidado`1[[...]], Ensamblado»).
    pub fn tipo_por_texto(&self, s: &str) -> Option<Tipo> {
        let mut p = 0;
        self.texto_tipo(s.as_bytes(), &mut p, 0)
    }

    fn texto_tipo(&self, s: &[u8], p: &mut usize, prof: u32) -> Option<Tipo> {
        if prof > 20 {
            return None;
        }
        let ini = *p;
        while *p < s.len() && !matches!(s[*p], b'[' | b']' | b',' | b'*' | b'&') {
            if s[*p] == b'\\' {
                *p += 1;
            }
            *p += 1;
        }
        let nombre = std::str::from_utf8(s.get(ini..*p)?).ok()?.trim().replace('+', "/").replace('\\', "");
        if nombre.is_empty() {
            return None;
        }
        let mut args = Vec::new();
        if s.get(*p) == Some(&b'[') && !matches!(s.get(*p + 1), Some(b']' | b',' | b'*')) {
            *p += 1;
            loop {
                let conj = s.get(*p) == Some(&b'[');
                if conj {
                    *p += 1;
                }
                args.push(self.texto_tipo(s, p, prof + 1)?);
                if conj {
                    while *p < s.len() && s[*p] != b']' {
                        *p += 1;
                    }
                    *p += 1;
                }
                match s.get(*p) {
                    Some(b',') => *p += 1,
                    Some(b']') => {
                        *p += 1;
                        break;
                    }
                    _ => return None,
                }
            }
        }
        let mut sufijos = Vec::new();
        loop {
            match s.get(*p) {
                Some(b'*') => {
                    sufijos.push(99);
                    *p += 1;
                }
                Some(b'[') => {
                    let mut r = 0;
                    *p += 1;
                    while let Some(b',' | b'*') = s.get(*p) {
                        r += (s[*p] == b',') as u32;
                        *p += 1;
                    }
                    if s.get(*p) != Some(&b']') || r > 32 {
                        return None;
                    }
                    *p += 1;
                    sufijos.push(if r == 0 { 0 } else { r + 1 });
                }
                _ => break,
            }
        }
        // El ensamblado que sigue a la coma solo interesa para distinguir externos.
        let mut asm = "";
        if s.get(*p) == Some(&b',') && (prof == 0 || s.get(*p + 1) == Some(&b' ')) {
            let r = std::str::from_utf8(&s[*p + 1..]).ok()?;
            asm = r.split([',', ']']).next().unwrap_or("").trim();
            if prof == 0 {
                *p = s.len();
            }
        }
        let propio = asm.is_empty() || asm == self.meta.texto(t::ASSEMBLY, 1, 7);
        let mut r = match self.por_nombre.get(&nombre).filter(|_| propio) {
            Some(d) => normal(self.nom_def(*d).clone(), args.into()),
            None => normal(Arc::new(nom_externo(&nombre, asm)), args.into()),
        };
        for x in sufijos {
            r = if x == 99 { Tipo::Ptr(Arc::new(r)) } else { Tipo::Mat(Arc::new(r), x) };
        }
        Some(r)
    }

    /// Referencias a ensamblados: (nombre, versión).
    pub fn ensamblados_ref(&self) -> Vec<(String, String)> {
        let me = &self.meta;
        (1..=me.filas(t::ASSEMBLYREF))
            .map(|f| {
                let v: Vec<String> = (0..4).map(|c| me.celda(t::ASSEMBLYREF, f, c).to_string()).collect();
                (me.texto(t::ASSEMBLYREF, f, 6).to_string(), v.join("."))
            })
            .collect()
    }
}

fn nom_externo(completo: &str, asm: &str) -> Nom {
    let mut partes = completo.split('/');
    let raiz = partes.next().unwrap_or("");
    let (ns, n) = raiz.rsplit_once('.').unwrap_or(("", raiz));
    let mk = |ns: &str, n: &str, padre: Option<Arc<Nom>>, c: &str| Nom {
        ns: ns.into(),
        nombre: n.into(),
        padre,
        def: 0,
        valor: api().buscar(c).map(|i| matches!(i.clase, Clase::Estructura | Clase::Enum)),
        ensamblado: asm.into(),
    };
    let mut c = raiz.to_string();
    let mut r = mk(ns, n, None, &c);
    for x in partes.take(60) {
        c = format!("{c}/{x}");
        r = mk("", x, Some(Arc::new(r)), &c);
    }
    r
}

pub fn tipo_system(n: &str) -> Tipo {
    tipo_ext("System", n)
}
pub fn tipo_ext(ns: &str, n: &str) -> Tipo {
    let c = format!("{ns}.{n}");
    Tipo::N(Arc::new(nom_externo(&c, "")), sin_args())
}

/// Lee un entero del ancho de `ti`. Devuelve valor (con su signo) y bytes.
pub fn entero_en(b: &[u8], p: usize, ti: &Tipo) -> Option<(i64, usize)> {
    Some(match ti {
        Tipo::Bool | Tipo::U1 => (*b.get(p)? as i64, 1),
        Tipo::I1 => (*b.get(p)? as i8 as i64, 1),
        Tipo::Char | Tipo::U2 => (u16_en(b, p)? as i64, 2),
        Tipo::I2 => (u16_en(b, p)? as i16 as i64, 2),
        Tipo::I4 => (u32_en(b, p)? as i32 as i64, 4),
        Tipo::U4 => (u32_en(b, p)? as i64, 4),
        Tipo::I8 | Tipo::U8 => (u64_en(b, p)? as i64, 8),
        _ => return None,
    })
}

fn cadena_ser(b: &[u8], p: &mut usize) -> Option<Option<String>> {
    if *b.get(*p)? == 0xff {
        *p += 1;
        return Some(None);
    }
    let (n, k) = comprimido(b, *p)?;
    *p += k;
    let s = b.get(*p..p.checked_add(n as usize)?)?;
    *p += n as usize;
    Some(Some(String::from_utf8_lossy(s).into_owned()))
}

/// Igualdad de firmas sin contar modificadores personalizados.
pub fn iguales(a: &Firma, b: &Firma) -> bool {
    a.params.len() == b.params.len()
        && a.n_gen == b.n_gen
        && a.con_this() == b.con_this()
        && igual_tipo(&a.ret, &b.ret)
        && a.params.iter().zip(&b.params).all(|(x, y)| igual_tipo(x, y))
}

/// Mismos parámetros y aridad, con `b` declarada en un tipo de argumentos `args`.
pub fn misma_forma(a: &Firma, b: &Firma, args: &[Tipo]) -> bool {
    let propios: Vec<Tipo> = (0..a.n_gen.min(1000)).map(Tipo::MVar).collect();
    a.params.len() == b.params.len() && a.n_gen == b.n_gen && a.con_this() == b.con_this() && a.params.iter().zip(&b.params).all(|(x, y)| igual_tipo(x, &y.sustituir(args, &propios)))
}

pub fn igual_tipo(a: &Tipo, b: &Tipo) -> bool {
    match (a, b) {
        (Tipo::Mod(_, _, x), y) | (y, Tipo::Mod(_, _, x)) => igual_tipo(x, y),
        (Tipo::N(n, x), Tipo::N(m, y)) => n == m && x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| igual_tipo(p, q)),
        (Tipo::Ptr(x), Tipo::Ptr(y)) | (Tipo::Ref(x), Tipo::Ref(y)) => igual_tipo(x, y),
        (Tipo::Mat(x, r), Tipo::Mat(y, s)) => r == s && igual_tipo(x, y),
        _ => a == b,
    }
}
