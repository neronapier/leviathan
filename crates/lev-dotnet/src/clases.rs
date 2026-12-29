//! Escritura de tipos: cabeceras, miembros, propiedades, eventos, registros, enumerados y delegados.

use crate::api::{Clase, Modo};
use crate::emision::{Emi, cadena, r4, r8};
use crate::meta::t;
use crate::metodo::{Global, Hecho, decompilar, desensamblar, nombres_genericos, nombres_params, refs_tipo};
use crate::modulo::{Accesor, Modulo, ValorAttr};
use crate::nombres::{Anot, Arch, Tipador, contexto_nulos, id, sanear};
use crate::tipos::*;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};

/// Propiedad automática a la que respalda un campo `<X>k__BackingField`.
pub fn propiedad_auto(m: &Modulo, campo: u32) -> Option<u32> {
    let n = m.meta.texto(t::FIELD, campo, 1);
    let nombre = n.strip_prefix('<')?.strip_suffix(">k__BackingField")?;
    if nombre.contains('.') {
        return None;
    }
    let d = *m.duenio_campo.get(campo as usize)?;
    let p = m.propiedades.get(&d)?.clone().find(|p| m.meta.texto(t::PROPERTY, *p, 1) == nombre)?;
    es_auto(m, p).then_some(p)
}

fn accesores<'x>(m: &'x Modulo, tabla: usize, fila: u32) -> &'x [(Accesor, u32)] {
    m.semantica.get(&(tabla, fila)).map_or(&[], |v| v)
}

/// `init`, a la espera de saber si algún método asigna la propiedad donde C# no lo admite (entonces, `set`).
fn marca_init(m: &Modulo, accesor: u32) -> String {
    match m.accesores.get(&accesor) {
        Some((_, t::PROPERTY, p)) => format!("\u{6}{p}\u{7}"),
        _ => "init".into(),
    }
}

fn es_auto(m: &Modulo, p: u32) -> bool {
    let a = accesores(m, t::PROPERTY, p);
    !a.is_empty() && a.iter().all(|x| m.tiene_attr(t::METHOD, x.1, "CompilerGeneratedAttribute"))
}

fn campo_respaldo(m: &Modulo, d: u32, p: u32) -> Option<u32> {
    let n = format!("<{}>k__BackingField", m.meta.texto(t::PROPERTY, p, 1));
    m.campos_de(d).find(|f| m.meta.texto(t::FIELD, *f, 1) == n)
}

/// Tipo generado por el compilador que solo se escribe si algo lo menciona.
pub fn tipo_oculto(m: &Modulo, d: u32) -> bool {
    let n = m.nom_def(d);
    n.nombre.contains('<') || (n.nombre.starts_with("VB$StateMachine_") || n.nombre.starts_with("_Closure$__")) && n.padre.is_some() || (n.padre.is_none() && m.tiene_attr(t::TYPEDEF, d, "EmbeddedAttribute") && m.tiene_attr(t::TYPEDEF, d, "CompilerGeneratedAttribute"))
}
/// Método de entrada que se escribe: si es el envoltorio `<Main>` de un `Main` asíncrono, el envuelto.
pub fn entrada(m: &Modulo) -> u32 {
    let p = m.meta.punto_entrada;
    if p >> 24 != t::METHOD as u32 {
        return 0;
    }
    let f = p & 0xffffff;
    // Un punto de entrada fuera de la tabla (metadatos dañados) es como no tenerlo.
    if f > m.meta.filas(t::METHOD) {
        return 0;
    }
    if m.meta.texto(t::METHOD, f, 3) != "<Main>" {
        return f;
    }
    let Ok(c) = crate::metodo::cuerpo_il(m, f) else { return f };
    let dentro = c.instrs.iter().take(6).find_map(|i| match i.arg {
        crate::il::Oper::Token(x) if i.op == 0x28 && x >> 24 == t::METHOD as u32 => Some(x & 0xffffff),
        _ => None,
    });
    dentro.filter(|x| matches!(m.meta.texto(t::METHOD, *x, 3), "Main" | "<Main>$") && m.duenio_metodo.get(*x as usize).copied().unwrap_or(0) == m.duenio_metodo[f as usize]).unwrap_or(f)
}

fn metodo_oculto(m: &Modulo, f: u32) -> bool {
    let n = m.meta.texto(t::METHOD, f, 3);
    (n.contains('<') && !n.contains('.') || n.starts_with("_Lambda$__")) && entrada(m) != f
}

pub fn sangrar(s: &str, n: usize) -> String {
    if n == 0 {
        return s.to_string();
    }
    let p = "    ".repeat(n);
    let mut r = String::with_capacity(s.len() + s.len() / 8);
    for l in s.split_inclusive('\n') {
        if l != "\n" {
            r.push_str(&p);
        }
        r.push_str(l);
    }
    r
}

pub struct Estadistica {
    pub metodos: usize,
    pub fallidos: usize,
    pub gotos: usize,
    pub opacas: usize,
    pub colas: usize,
    /// Métodos cuyo IL se retiró del ensamblado, y los que el recortador dejó en un `throw`.
    pub sin_il: usize,
    pub recortados: usize,
}

pub struct Archivo {
    pub texto: String,
    pub notas: Vec<String>,
    pub refs: HashSet<u32>,
    pub est: Estadistica,
    pub inseguro: bool,
}

struct Tipos<'x, 'a> {
    g: &'x Global<'x, 'a>,
    m: &'x Modulo<'a>,
    arch: &'x Arch,
    hechos: HashMap<u32, Result<Hecho, String>>,
    ver: HashSet<(usize, u32)>,
    notas: Vec<String>,
    inseguro: bool,
    /// Registro no posicional: su `Deconstruct`, si lo hay, se escribe.
    sin_deconstruir: bool,
    /// Tipos sintetizados que solo se mencionan en atributos.
    de_atributos: HashSet<u32>,
    /// Atributos del constructor primario, que van delante del tipo.
    at_primario: String,
}

/// Escribe un tipo de primer nivel completo (con marcas de tipo por resolver).
pub fn escribir(g: &Global, arch: &Arch, d: u32) -> Archivo {
    let m = g.m;
    let mut x = Tipos { g, m, arch, hechos: HashMap::new(), ver: HashSet::new(), notas: vec![], inseguro: false, sin_deconstruir: false, de_atributos: HashSet::new(), at_primario: String::new() };
    // Clausura de lo que hay que escribir: lo visible y lo oculto que se mencione.
    let mut tipos = vec![d];
    let mut metodos: Vec<u32> = Vec::new();
    x.ver.insert((t::TYPEDEF, d));
    let mut externas: HashSet<u32> = HashSet::new();
    let mut n_t = 0;
    loop {
        while n_t < tipos.len() {
            let y = tipos[n_t];
            n_t += 1;
            for h in &m.hijos[y as usize] {
                if !tipo_oculto(m, *h) && x.ver.insert((t::TYPEDEF, *h)) {
                    tipos.push(*h);
                }
            }
            for f in m.metodos_de(y) {
                if !metodo_oculto(m, f) && x.ver.insert((t::METHOD, f)) {
                    metodos.push(f);
                }
            }
        }
        let tanda = std::mem::take(&mut metodos);
        if tanda.is_empty() {
            break;
        }
        let hechos: Vec<(u32, Result<Hecho, String>)> = tanda.par_iter().filter(|f| (m.meta.celda(t::METHOD, **f, 0) != 0 || m.sin_il(**f)) && !x.saltar(**f)).map(|f| (*f, decompilar(g, arch, *f))).collect();
        for (f, h) in hechos {
            let mut refs: HashSet<(usize, u32)> = HashSet::new();
            if let Ok(h) = &h {
                refs.extend(&h.refs);
            }
            if let Some(s) = m.firma_metodo(f) {
                refs_tipo(&s.ret, &mut refs);
                s.params.iter().for_each(|p| refs_tipo(p, &mut refs));
            }
            let mut refs: Vec<_> = refs.into_iter().collect();
            refs.sort_unstable();
            for (tb, fila) in refs {
                let duenio = match tb {
                    t::METHOD => m.duenio_metodo[fila as usize],
                    t::FIELD => m.duenio_campo[fila as usize],
                    _ => fila,
                };
                let mut raiz = duenio;
                while m.padre[raiz as usize] != 0 {
                    raiz = m.padre[raiz as usize];
                }
                if raiz != d {
                    if tipo_oculto(m, raiz) {
                        externas.insert(raiz);
                    }
                    continue;
                }
                match tb {
                    t::TYPEDEF => {
                        if x.ver.insert((tb, fila)) {
                            tipos.push(fila);
                        }
                    }
                    t::METHOD => {
                        if x.ver.insert((tb, fila)) {
                            metodos.push(fila);
                        }
                    }
                    _ => {
                        x.ver.insert((tb, fila));
                    }
                }
            }
            x.hechos.insert(f, h);
        }
    }
    for y in &tipos {
        for f in m.campos_de(*y) {
            if let Some(d2) = m.tipo_campo(f).nom().filter(|n| n.def != 0 && n.padre.is_none() && tipo_oculto(m, n.def)) {
                externas.insert(d2.def);
            }
        }
    }
    let mut o = String::new();
    x.tipo(d, 0, &mut o);
    externas.extend(x.de_atributos.iter().filter(|r| **r != d));
    let mut est = Estadistica { metodos: x.hechos.len(), fallidos: 0, gotos: 0, opacas: 0, colas: 0, sin_il: 0, recortados: 0 };
    let mut filas: Vec<_> = x.hechos.keys().copied().collect();
    filas.sort_unstable();
    for f in filas {
        let donde = format!("{}::{}", m.nom_def(m.duenio_metodo[f as usize]).completo().escape_debug(), m.meta.texto(t::METHOD, f, 3).escape_debug());
        match &x.hechos[&f] {
            Ok(h) => {
                est.gotos += h.gotos;
                est.opacas += h.opacas;
                est.colas += h.colas;
                est.recortados += h.texto.contains("(\"Linked away\");") as usize;
                let mut n = h.notas.clone();
                n.dedup();
                x.notas.extend(n.into_iter().map(|n| format!("{donde}: {n}")));
            }
            // Se cuentan juntos: una nota por cada uno no diría nada más.
            Err(e) if e == crate::formas::SIN_IL => est.sin_il += 1,
            Err(e) => {
                est.fallidos += 1;
                x.notas.push(format!("{donde}: sin traducir ({e}); se muestra su IL"));
            }
        }
    }
    let inseguro = x.inseguro || x.hechos.values().any(|h| h.as_ref().is_ok_and(|h| h.inseguro));
    Archivo { texto: o, notas: x.notas, refs: externas, est, inseguro }
}

impl<'x, 'a> Tipos<'x, 'a> {
    /// Miembros sintetizados que el compilador volverá a generar.
    fn saltar(&self, f: u32) -> bool {
        let m = self.m;
        let d = m.duenio_metodo[f as usize];
        if !m.tiene_attr(t::METHOD, f, "CompilerGeneratedAttribute") {
            return false;
        }
        if let Some((_, tb, fila)) = m.accesores.get(&f) {
            if *tb == t::PROPERTY {
                return (es_auto(m, *fila) && campo_respaldo(m, d, *fila).is_some()) || (self.es_registro(d) && m.meta.texto(t::PROPERTY, *fila, 1) == "EqualityContract");
            }
            if *tb == t::EVENT {
                return self.evento_campo(d, *fila).is_some();
            }
        }
        let n = m.meta.texto(t::METHOD, f, 3);
        self.es_registro(d) && !n.contains('<') && !(n == "Deconstruct" && self.sin_deconstruir)
    }

    fn evento_campo(&self, d: u32, e: u32) -> Option<u32> {
        let m = self.m;
        let n = m.meta.texto(t::EVENT, e, 1);
        let ok = accesores(m, t::EVENT, e).iter().all(|a| m.tiene_attr(t::METHOD, a.1, "CompilerGeneratedAttribute"));
        if !ok {
            return None;
        }
        m.campos_de(d).find(|f| m.meta.texto(t::FIELD, *f, 1) == n)
    }

    fn es_registro(&self, d: u32) -> bool {
        let m = self.m;
        m.metodos_de(d).any(|f| {
            let n = m.meta.texto(t::METHOD, f, 3);
            n == "<Clone>$" || (n == "PrintMembers" && m.nom_def(d).valor == Some(true) && m.tiene_attr(t::METHOD, f, "CompilerGeneratedAttribute"))
        })
    }

    fn tipador(&self, d: u32, metodo: u32) -> Tipador<'x, 'a> {
        Tipador {
            m: self.m,
            n: self.g.n,
            arch: self.arch,
            gt: nombres_genericos(self.m, t::TYPEDEF, d),
            gm: if metodo != 0 { nombres_genericos(self.m, t::METHOD, metodo) } else { vec![] },
        }
    }

    // ---- Atributos ----

    fn valor(&self, tp: &Tipador, v: &ValorAttr, esperado: &Tipo) -> String {
        match v {
            ValorAttr::Entero(ti, n) => {
                let mut e = Emi::nuevo(tp, &[], vec![], 1, 0);
                let s = e.entero(*n, ti).0;
                if (*esperado == Tipo::Objeto || *n == 0) && matches!(ti, Tipo::I1 | Tipo::U1 | Tipo::I2 | Tipo::U2) { format!("({}){s}", tp.tipo(ti)) } else { s }
            }
            ValorAttr::R4(x) => r4(*x),
            ValorAttr::R8(x) => r8(*x),
            ValorAttr::Cadena(None) | ValorAttr::Tipo(None) | ValorAttr::Matriz(_, None) => "null".into(),
            ValorAttr::Cadena(Some(s)) => cadena(&s.encode_utf16().collect::<Vec<_>>()),
            ValorAttr::Tipo(Some(ti)) => format!("typeof({})", tp.tipo(ti)),
            ValorAttr::Matriz(ti, Some(v)) => {
                let x: Vec<String> = v.iter().map(|x| self.valor(tp, x, ti)).collect();
                format!("new {}[] {{ {} }}", tp.tipo(ti), x.join(", "))
            }
        }
    }

    pub fn atributos(&mut self, tp: &Tipador, tabla: usize, fila: u32, destino: &str) -> Vec<String> {
        const OCULTOS: &[&str] = &[
            "CompilerGeneratedAttribute", "NullableAttribute", "NullableContextAttribute", "NullablePublicOnlyAttribute", "ExtensionAttribute",
            "IsReadOnlyAttribute", "IsByRefLikeAttribute", "ParamArrayAttribute", "DynamicAttribute", "TupleElementNamesAttribute",
            "AsyncStateMachineAttribute", "IteratorStateMachineAttribute", "AsyncIteratorStateMachineAttribute", "RequiredMemberAttribute",
            "CompilerFeatureRequiredAttribute", "RefSafetyRulesAttribute", "IsUnmanagedAttribute", "ScopedRefAttribute", "NativeIntegerAttribute",
            "DecimalConstantAttribute", "PreserveBaseOverridesAttribute", "EmbeddedAttribute", "RequiresLocationAttribute", "FixedBufferAttribute",
            "ParamCollectionAttribute", "DefaultMemberAttribute", "UnverifiableCodeAttribute", "ExtensionMarkerAttribute",
        ];
        let m = self.m;
        let mut r = Vec::new();
        for ca in m.filas_attr(tabla, fila) {
            let (ns, n) = m.nombre_attr(*ca);
            if (OCULTOS.contains(&n) && (ns.starts_with("System") || ns == "Microsoft.CodeAnalysis")) || (n == "DebuggerStepThroughAttribute" && m.tiene_attr(tabla, fila, "AsyncStateMachineAttribute")) {
                continue;
            }
            // El compilador marca así los ref struct para compiladores antiguos.
            if n == "ObsoleteAttribute" && m.tiene_attr(tabla, fila, "IsByRefLikeAttribute") {
                continue;
            }
            if n == "ObsoleteAttribute" && tabla == t::METHOD && m.tiene_attr(tabla, fila, "CompilerFeatureRequiredAttribute") {
                continue;
            }
            if tabla == t::ASSEMBLY && matches!(n, "SecurityPermissionAttribute" | "TargetFrameworkAttribute" | "ReferenceAssemblyAttribute") {
                continue;
            }
            let Some(a) = m.leer_attr(*ca) else {
                self.notas.push(format!("atributo ilegible {ns}.{n}"));
                r.push(format!("// atributo ilegible: {}", n.escape_debug()));
                continue;
            };
            let mut args: Vec<String> = a.fijos.iter().zip(&a.ctor.params).map(|(v, p)| self.valor(tp, v, p)).collect();
            args.extend(a.nombrados.iter().map(|(n, v)| format!("{} = {}", id(n), self.valor(tp, v, &Tipo::Desconocido))));
            let nombre = tp.tipo(&a.ctor.decl);
            if let Some(n) = a.ctor.decl.nom().filter(|n| n.def != 0) {
                let mut raiz = n.def;
                while m.padre[raiz as usize] != 0 {
                    raiz = m.padre[raiz as usize];
                }
                if tipo_oculto(m, raiz) {
                    self.de_atributos.insert(raiz);
                }
            }
            let args = if args.is_empty() { String::new() } else { format!("({})", args.join(", ")) };
            if !self.admite_attr(&a.ctor.decl, tabla, fila) {
                r.push(format!("/* [{destino}{nombre}{args}]: C# no admite este atributo aquí */"));
                continue;
            }
            r.push(format!("[{destino}{nombre}{args}]"));
        }
        r
    }

    /// ¿Admite C# el atributo en ese sitio? Otros compiladores no comprueban `AttributeUsage`.
    fn admite_attr(&self, ti: &Tipo, tabla: usize, fila: u32) -> bool {
        let m = self.m;
        let Some(n) = ti.nom() else { return true };
        let clase = if tabla == t::TYPEDEF { Some(m.info_def(fila).clase) } else { None };
        let uso = if n.def != 0 {
            match m.attr(t::TYPEDEF, n.def, "AttributeUsageAttribute").and_then(|a| a.fijos.into_iter().next()) {
                Some(ValorAttr::Entero(_, v)) => v,
                _ => return true,
            }
        } else {
            match (&*n.ns, &*n.nombre) {
                ("System.Diagnostics", "DebuggerNonUserCodeAttribute") => 0xec,
                ("System.Diagnostics", "DebuggerStepThroughAttribute") => 0x6c,
                ("System.Diagnostics", "DebuggerHiddenAttribute") => 0xe0,
                ("System", "SerializableAttribute") => 0x101c,
                _ => return true,
            }
        };
        let sitio = match (tabla, clase) {
            (t::ASSEMBLY, _) => 1,
            (t::MODULE, _) => 2,
            (_, Some(Clase::Interfaz)) => 0x400,
            (_, Some(Clase::Estructura)) => 8,
            (_, Some(Clase::Enum)) => 0x10,
            (_, Some(Clase::Delegado)) => 0x1000,
            (_, Some(_)) => 4,
            (t::METHOD, _) => 0x60,
            (t::PROPERTY, _) => 0x80,
            (t::FIELD, _) => 0x100,
            (t::EVENT, _) => 0x200,
            (t::PARAM, _) => 0x2800,
            (t::GENERICPARAM, _) => 0x4000,
            _ => return true,
        };
        uso & sitio != 0
    }

    fn interop(&self, tp: &Tipador, n: &str) -> String {
        tp.tipo(&crate::modulo::tipo_ext("System.Runtime.InteropServices", n))
    }

    fn marshal(&self, tp: &Tipador, tabla: usize, fila: u32, destino: &str) -> Option<String> {
        let me = &self.m.meta;
        for f in 1..=me.filas(t::FIELDMARSHAL) {
            if me.codificada(t::FIELDMARSHAL, f, 0) == (tabla, fila) {
                let b = me.blob_de(t::FIELDMARSHAL, f, 1);
                let u = self.interop(tp, "UnmanagedType");
                let mut args = vec![format!("({u}){}", b.first()?)];
                let num = |p: &mut usize| {
                    let r = crate::meta::comprimido(b, *p)?;
                    *p += r.1;
                    Some(r.0)
                };
                let mut p = 1;
                match b[0] {
                    0x17 => {
                        if let Some(n) = num(&mut p) {
                            args.push(format!("SizeConst = {n}"));
                        }
                    }
                    0x1e => {
                        if let Some(n) = num(&mut p) {
                            args.push(format!("SizeConst = {n}"));
                        }
                        if let Some(n) = num(&mut p) {
                            args.push(format!("ArraySubType = ({u}){n}"));
                        }
                    }
                    0x2a => {
                        if let Some(n) = num(&mut p).filter(|n| *n != 0x50) {
                            args.push(format!("ArraySubType = ({u}){n}"));
                        }
                        let idx = num(&mut p);
                        let tam = num(&mut p);
                        let con = num(&mut p);
                        if let Some(i) = idx.filter(|_| con != Some(0)) {
                            args.push(format!("SizeParamIndex = {i}"));
                        }
                        if let Some(n) = tam.filter(|n| *n != 0) {
                            args.push(format!("SizeConst = {n}"));
                        }
                    }
                    _ => {}
                }
                return Some(format!("[{destino}{}({})]", self.interop(tp, "MarshalAs"), args.join(", ")));
            }
        }
        None
    }

    // ---- Genéricos ----

    fn genericos(&mut self, tp: &Tipador, tabla: usize, fila: u32, propios_desde: usize, ctx: u8, con_restr: bool) -> (String, String) {
        let m = self.m;
        let filas = m.genericos(tabla, fila);
        if filas.len() <= propios_desde {
            return (String::new(), String::new());
        }
        let nombres = if tabla == t::METHOD { &tp.gm } else { &tp.gt };
        let mut ps = Vec::new();
        let mut rs = String::new();
        for (i, g) in filas.iter().enumerate().skip(propios_desde) {
            let fl = m.meta.celda(t::GENERICPARAM, *g, 1);
            let at = self.atributos(tp, t::GENERICPARAM, *g, "").join(" ");
            let var = match fl & 3 {
                1 => "out ",
                2 => "in ",
                _ => "",
            };
            ps.push(format!("{at}{}{var}{}", if at.is_empty() { "" } else { " " }, nombres[i]));
            if !con_restr {
                continue;
            }
            let mut r: Vec<String> = Vec::new();
            let nul = match m.attr(t::GENERICPARAM, *g, "NullableAttribute").and_then(|a| a.fijos.into_iter().next()) {
                Some(ValorAttr::Entero(_, v)) => v as u8,
                _ => ctx,
            };
            let mut hay_tipo = false;
            let no_manejado = m.tiene_attr(t::GENERICPARAM, *g, "IsUnmanagedAttribute");
            if no_manejado {
                r.push("unmanaged".into());
            } else if fl & 8 != 0 {
                r.push("struct".into());
            } else if fl & 4 != 0 {
                r.push(if nul == 2 { "class?".into() } else { "class".into() });
            }
            for c in 1..=m.meta.filas(t::GENERICPARAMCONSTRAINT) {
                if m.meta.celda(t::GENERICPARAMCONSTRAINT, c, 0) != *g {
                    continue;
                }
                let (tb, f) = m.meta.codificada(t::GENERICPARAMCONSTRAINT, c, 1);
                let ti = m.tipo_de(tb, f, 0);
                let base = ti.pelado().clone();
                if base.es("System", "ValueType") && fl & 8 != 0 {
                    continue;
                }
                hay_tipo = true;
                let a = Anot::de(m, t::GENERICPARAMCONSTRAINT, c, ctx);
                r.push(tp.con(&base, &a));
            }
            if r.is_empty() && nul == 1 && !hay_tipo {
                r.push("notnull".into());
            }
            if fl & 0x10 != 0 && fl & 8 == 0 {
                r.push("new()".into());
            }
            if fl & 0x20 != 0 {
                r.push("allows ref struct".into());
            }
            if !r.is_empty() {
                rs.push_str(&format!(" where {} : {}", nombres[i], r.join(", ")));
            }
        }
        (format!("<{}>", ps.join(", ")), rs)
    }

    // ---- Tipos ----

    fn acceso_tipo(&self, d: u32) -> &'static str {
        // En un ensamblado ofuscado, un miembro puede exponer un tipo menos accesible que él.
        match self.m.expuestos().get(&d).copied().unwrap_or(self.m.meta.celda(t::TYPEDEF, d, 0) & 7) {
            // Los tipos sintetizados se escriben junto a miembros `internal` que los mencionan.
            3 if self.m.nom_def(self.m.padre[d as usize]).nombre.contains('<') => "internal",
            0 => "internal",
            1 | 2 => "public",
            3 => "private",
            4 => "protected",
            5 => "internal",
            6 => "private protected",
            _ => "protected internal",
        }
    }

    fn tipo(&mut self, d: u32, n: usize, o: &mut String) {
        let m = self.m;
        let mut s = String::new();
        let info = m.info_def(d);
        let fl = m.meta.celda(t::TYPEDEF, d, 0);
        let tp = self.tipador(d, 0);
        let ctx = contexto_nulos(m, d, 0);
        for a in self.atributos(&tp, t::TYPEDEF, d, "") {
            s.push_str(&a);
            s.push('\n');
        }
        if fl & 0x2000 != 0 && fl & 0x20 == 0 {
            s.push_str(&format!("[{}]\n", tp.tipo(&crate::modulo::tipo_system("SerializableAttribute"))).replace("Attribute]", "]"));
        }
        self.disposicion(&tp, d, info.clase, fl, &mut s);
        let nombre = id(&self.g.n.tipo[d as usize]);
        let padre = m.padre[d as usize];
        let heredados = if padre != 0 { m.genericos(t::TYPEDEF, padre).len() } else { 0 };
        let (gs, rs) = self.genericos(&tp, t::TYPEDEF, d, heredados, ctx, true);
        let acc = self.acceso_tipo(d);
        match info.clase {
            Clase::Enum => {
                let base = if info.subyacente == Tipo::I4 { String::new() } else { format!(" : {}", tp.tipo(&info.subyacente)) };
                s.push_str(&format!("{acc} enum {nombre}{base}\n{{\n"));
                let mut filas: Vec<u32> = m.campos_de(d).filter(|f| m.constantes.contains_key(&(t::FIELD, *f))).collect();
                let k = filas.len();
                for (i, f) in filas.drain(..).enumerate() {
                    for a in self.atributos(&tp, t::FIELD, f, "") {
                        s.push_str(&format!("    {a}\n"));
                    }
                    let v = m.constante(m.constantes[&(t::FIELD, f)]);
                    let v = match v {
                        ValorAttr::Entero(ti, v) => {
                            if ti == Tipo::U8 { (v as u64).to_string() } else { v.to_string() }
                        }
                        _ => "0".into(),
                    };
                    s.push_str(&format!("    {} = {v}{}\n", id(&self.g.n.campo[f as usize]), if i + 1 < k { "," } else { "" }));
                }
                s.push_str("}\n");
            }
            Clase::Delegado => {
                let inv = m.metodos_de(d).find(|f| m.meta.texto(t::METHOD, *f, 3) == "Invoke");
                if let Some(f) = inv {
                    let firma = m.firma_metodo(f).unwrap_or_default();
                    let ctxm = contexto_nulos(m, d, f);
                    let (r, ps) = self.firma(&tp, f, &firma, ctxm, false, &[]);
                    let ins = usa_puntero(&firma);
                    self.inseguro |= ins;
                    s.push_str(&format!("{acc} {}delegate {r} {nombre}{gs}({ps}){rs};\n", if ins { "unsafe " } else { "" }));
                }
            }
            _ => {
                let mut mods = String::new();
                if info.clase == Clase::Clase {
                    match fl & 0x180 {
                        0x180 => mods.push_str("static "),
                        0x80 => mods.push_str("abstract "),
                        0x100 => mods.push_str("sealed "),
                        _ => {}
                    }
                } else if info.clase == Clase::Estructura {
                    if m.tiene_attr(t::TYPEDEF, d, "IsReadOnlyAttribute") {
                        mods.push_str("readonly ");
                    }
                    if info.por_ref {
                        mods.push_str("ref ");
                    }
                }
                let registro = self.es_registro(d);
                let clave = match (info.clase, registro) {
                    (Clase::Interfaz, _) => "interface",
                    (Clase::Estructura, false) => "struct",
                    (Clase::Estructura, true) => "record struct",
                    (_, true) => "record",
                    _ => "class",
                };
                let mut cuerpo = String::new();
                let (primario, cadena_base) = self.miembros(d, &tp, ctx, registro, &mut cuerpo);
                s.push_str(&std::mem::take(&mut self.at_primario));
                let ins = self.tipo_inseguro(d);
                self.inseguro |= ins || m.metodos_de(d).any(|f| self.hechos.get(&f).is_some_and(|h| h.as_ref().is_ok_and(|h| h.bloque_inseguro)));
                let ins = ins && !self.hay_espera(d);
                if ins {
                    // `ref` va pegado a `struct`.
                    let i = if mods.ends_with("ref ") { mods.len() - 4 } else { mods.len() };
                    mods.insert_str(i, "unsafe ");
                }
                // Lista de bases.
                let mut bases: Vec<String> = Vec::new();
                if info.clase == Clase::Clase {
                    if let Some(b) = &info.base {
                        if *b != Tipo::Objeto || cadena_base.is_some() {
                            let (bt, bf) = m.meta.codificada(t::TYPEDEF, d, 3);
                            let _ = (bt, bf);
                            let mut a = Anot::de(m, t::TYPEDEF, d, ctx);
                            // Las marcas del propio tipo describen su base.
                            if a.nulos.is_empty() {
                                a.contexto = 1;
                            }
                            bases.push(format!("{}{}", sin_interrogante(tp.con(b, &a)), cadena_base.unwrap_or_default()));
                        }
                    }
                }
                let propio = m.tipo_propio(d);
                for f in m.interfaces.get(&d).into_iter().flatten() {
                    let (a, b) = m.meta.codificada(t::INTERFACEIMPL, *f, 1);
                    let ti = m.tipo_de(a, b, 0);
                    if registro && ti.es("System", "IEquatable`1") && ti.args().first() == Some(&propio) {
                        continue;
                    }
                    let a = Anot::de(m, t::INTERFACEIMPL, *f, ctx);
                    bases.push(sin_interrogante(tp.con(&ti, &a)));
                }
                let bases = if bases.is_empty() { String::new() } else { format!(" : {}", bases.join(", ")) };
                s.push_str(&format!("{acc} {mods}{clave} {nombre}{gs}{}{bases}{rs}", primario.map_or(String::new(), |p| format!("({p})"))));
                if registro && cuerpo.is_empty() {
                    s.push_str(";\n");
                } else {
                    s.push_str("\n{\n");
                    s.push_str(&sangrar(cuerpo.trim_start_matches('\n'), 1));
                    s.push_str("}\n");
                }
            }
        }
        o.push_str(&sangrar(&s, n));
    }

    /// ¿Hay algún método con `await` en el tipo o en los que contiene?
    fn hay_espera(&self, d: u32) -> bool {
        let mut cola = vec![d];
        let mut i = 0;
        while i < cola.len() {
            if self.m.metodos_de(cola[i]).any(|f| matches!(self.hechos.get(&f), Some(Ok(h)) if h.espera)) {
                return true;
            }
            cola.extend(&self.m.hijos[cola[i] as usize]);
            i += 1;
        }
        false
    }

    fn pide_inseguro(&self, f: u32) -> bool {
        matches!(self.hechos.get(&f), Some(Ok(h)) if h.inseguro)
    }

    /// Añade `unsafe` a la declaración del miembro escrito desde `ini`.
    fn poner_inseguro(o: &mut String, ini: usize) {
        let mut p = ini;
        while let Some(l) = o[p..].lines().next() {
            if l.trim().is_empty() || l.starts_with(['[', '#', '/']) {
                p += l.len() + 1;
                if p >= o.len() {
                    return;
                }
                continue;
            }
            let mut q = p;
            while let Some(w) = o[q..].split_inclusive(' ').next().filter(|w| matches!(*w, "public " | "private " | "protected " | "internal " | "static ")) {
                q += w.len();
            }
            return o.insert_str(q, "unsafe ");
        }
    }

    fn tipo_inseguro(&self, d: u32) -> bool {
        let m = self.m;
        m.campos_de(d).any(|f| m.tiene_attr(t::FIELD, f, "FixedBufferAttribute") || m.tipo_campo(f).alguno(&mut |x| matches!(x, Tipo::Ptr(_) | Tipo::Func(_))))
            || m.metodos_de(d).any(|f| self.hechos.get(&f).is_some_and(|h| h.as_ref().is_ok_and(|h| h.inseguro)) || m.firma_metodo(f).is_some_and(|s| usa_puntero(&s)))
    }

    fn disposicion(&self, tp: &Tipador, d: u32, clase: Clase, fl: u32, s: &mut String) {
        let m = self.m;
        let me = &m.meta;
        let fila = (1..=me.filas(t::CLASSLAYOUT)).find(|f| me.celda(t::CLASSLAYOUT, *f, 2) == d);
        let (pack, tam) = fila.map_or((0, 0), |f| (me.celda(t::CLASSLAYOUT, f, 0), me.celda(t::CLASSLAYOUT, f, 1)));
        let disp = fl & 0x18;
        let cs = fl & 0x30000;
        let normal = match clase {
            Clase::Estructura => 8,
            _ => 0,
        };
        if clase == Clase::Interfaz || clase == Clase::Enum || clase == Clase::Delegado {
            return;
        }
        // Una estructura vacía lleva tamaño 1 puesto por el compilador.
        let vacia = clase == Clase::Estructura && tam == 1 && pack == 0 && m.campos_de(d).all(|f| me.celda(t::FIELD, f, 0) & 0x10 != 0);
        if disp == normal && cs == 0 && (fila.is_none() || vacia) {
            return;
        }
        let k = self.interop(tp, "LayoutKind");
        let mut a = vec![format!("{k}.{}", match disp { 8 => "Sequential", 0x10 => "Explicit", _ => "Auto" })];
        if pack != 0 {
            a.push(format!("Pack = {pack}"));
        }
        if tam != 0 && !vacia {
            a.push(format!("Size = {tam}"));
        }
        if cs != 0 {
            a.push(format!("CharSet = {}.{}", self.interop(tp, "CharSet"), if cs == 0x10000 { "Unicode" } else { "Auto" }));
        }
        s.push_str(&format!("[{}({})]\n", self.interop(tp, "StructLayout"), a.join(", ")));
    }

    // ---- Firmas ----

    /// Tipo de retorno y lista de parámetros. `omitir_attr` evita repetir atributos en registros.
    fn firma(&mut self, tp: &Tipador, f: u32, firma: &Firma, ctx: u8, ext: bool, nombres: &[String]) -> (String, String) {
        let m = self.m;
        let filas = m.filas_param(f, firma.params.len());
        let modos = m.info_def(m.duenio_metodo[f as usize]).metodos.get(m.meta.texto(t::METHOD, f, 3)).and_then(|v| v.iter().find(|x| x.fila == f).map(|x| x.modos.clone())).unwrap_or_default();
        let a = Anot::de(m, t::PARAM, filas[0], ctx);
        let mut r = tp.con(&firma.ret, &a);
        if firma.ret.pelado().es_ref() && (m.tiene_attr(t::PARAM, filas[0], "IsReadOnlyAttribute") || es_in(&firma.ret)) {
            r = r.replacen("ref ", "ref readonly ", 1);
        }
        let nombres: Vec<String> = if nombres.is_empty() { nombres_params(m, f, firma.params.len()) } else { nombres.to_vec() };
        // Último parámetro obligatorio: los opcionales de C# van todos detrás.
        let opcional = |i: usize| {
            let x = filas[i + 1];
            x != 0 && (m.constantes.contains_key(&(t::PARAM, x)) || m.tiene_attr(t::PARAM, x, "DecimalConstantAttribute") || m.tiene_attr(t::PARAM, x, "DateTimeConstantAttribute")) || modos.get(i) == Some(&Modo::Params)
        };
        let ultimo_fijo = (0..firma.params.len()).rev().find(|i| !opcional(*i)).map_or(0, |i| i + 1);
        let mut ps = Vec::new();
        for (i, p) in firma.params.iter().enumerate() {
            let fila = filas[i + 1];
            let a = Anot::de(m, t::PARAM, fila, ctx);
            let mut s = String::new();
            for x in self.atributos(tp, t::PARAM, fila, "") {
                if !x.starts_with("//") {
                    s.push_str(&x);
                    s.push(' ');
                }
            }
            let pf = m.meta.celda(t::PARAM, fila, 0);
            if pf & 0x2000 != 0 {
                if let Some(x) = self.marshal(tp, t::PARAM, fila, "") {
                    s.push_str(&x);
                    s.push(' ');
                }
            }
            let modo = modos.get(i).copied().unwrap_or(Modo::Normal);
            let con_const = m.constantes.contains_key(&(t::PARAM, fila)) || m.tiene_attr(t::PARAM, fila, "DecimalConstantAttribute") || m.tiene_attr(t::PARAM, fila, "DateTimeConstantAttribute");
            if con_const && i < ultimo_fijo && m.constantes.contains_key(&(t::PARAM, fila)) {
                // Valor por defecto delante de un parámetro obligatorio: solo cabe como atributo.
                let v = self.por_defecto(tp, fila, p);
                s.push_str(&format!("[{}, {}({v})] ", self.interop(tp, "OptionalAttribute"), self.interop(tp, "DefaultParameterValueAttribute")));
            }
            if pf & 1 != 0 && !matches!(modo, Modo::In | Modo::RefLectura) {
                s.push_str(&format!("[{}] ", self.interop(tp, "InAttribute")).replace("Attribute]", "]"));
            }
            if pf & 2 != 0 && modo != Modo::Out {
                s.push_str(&format!("[{}] ", self.interop(tp, "OutAttribute")).replace("Attribute]", "]"));
            }
            if pf & 0x10 != 0 && !con_const {
                s.push_str(&format!("[{}] ", self.interop(tp, "OptionalAttribute")).replace("Attribute]", "]"));
            }
            if ext && i == 0 {
                s.push_str("this ");
            }
            if m.tiene_attr(t::PARAM, fila, "ScopedRefAttribute") && modo != Modo::Params {
                s.push_str("scoped ");
            }
            if modo == Modo::Params {
                s.push_str("params ");
            }
            let ti = tp.con(p, &a);
            let ti = match modo {
                Modo::Out => ti.replacen("ref ", "out ", 1),
                Modo::In => ti.replacen("ref ", "in ", 1),
                Modo::RefLectura => ti.replacen("ref ", "ref readonly ", 1),
                _ => ti,
            };
            s.push_str(&format!("{ti} {}", id(&nombres[i])));
            if con_const && i >= ultimo_fijo {
                s.push_str(&format!(" = {}", self.por_defecto(tp, fila, p)));
            }
            ps.push(s);
        }
        if firma.conv & 0xf == 5 {
            ps.push("__arglist".into());
        }
        (r, ps.join(", "))
    }

    fn por_defecto(&mut self, tp: &Tipador, fila: u32, p: &Tipo) -> String {
        let m = self.m;
        if let Some(a) = m.attr(t::PARAM, fila, "DecimalConstantAttribute") {
            if let Some(s) = decimal_attr(&a.fijos) {
                return s;
            }
        }
        match m.constantes.get(&(t::PARAM, fila)) {
            Some(c) => self.constante(tp, *c, p),
            None => "default".into(),
        }
    }

    fn constante(&mut self, tp: &Tipador, c: u32, ti: &Tipo) -> String {
        let m = self.m;
        let ti = ti.pelado();
        let real = if ti.es("System", "Nullable`1") { ti.args().first().cloned().unwrap_or_default() } else { ti.clone() };
        match m.constante(c) {
            ValorAttr::Cadena(None) => if m.es_valor(ti) == Some(false) || ti.es("System", "Nullable`1") { "null".into() } else { "default".into() },
            ValorAttr::Cadena(Some(_)) => cadena(&m.constante_utf16(c)),
            ValorAttr::Entero(tc, v) => {
                let mut e = Emi::nuevo(tp, &[], vec![], 1, 0);
                let como = match m.es_enum(&real) {
                    Some(true) => real,
                    _ if real.es_entero() => real,
                    // Enumerado de una dependencia que no conocemos.
                    _ if m.es_valor(&real) == Some(true) && real.nom().is_some() => return if v < 0 { format!("unchecked(({})({v}))", tp.tipo(&real)) } else { format!("({}){v}", tp.tipo(&real)) },
                    _ => tc,
                };
                e.entero(v, &como).0
            }
            ValorAttr::R4(x) => r4(x),
            ValorAttr::R8(x) => r8(x),
            _ => "default".into(),
        }
    }

    // ---- Miembros ----

    fn acceso(fl: u32) -> &'static str {
        match fl & 7 {
            2 => "private protected ",
            3 => "internal ",
            4 => "protected ",
            5 => "protected internal ",
            6 => "public ",
            _ => "private ",
        }
    }

    /// Declaración de interfaz que implementa explícitamente un método con nombre calificado.
    fn explicita(&self, _d: u32, f: u32) -> Option<(Tipo, String)> {
        let (t, n) = self.m.explicita(f)?;
        Some((t, self.m.metodo_explicito(f).map_or(n, |x| self.g.n.metodo[x as usize].clone())))
    }

    /// Interfaz de un miembro explícito, con los nombres de tupla con los que la declara el tipo.
    fn prefijo_explicito(&self, tp: &Tipador, d: u32, i: &Tipo) -> String {
        let m = self.m;
        for f in m.interfaces.get(&d).into_iter().flatten() {
            let (a, b) = m.meta.codificada(t::INTERFACEIMPL, *f, 1);
            if m.tipo_de(a, b, 0) == *i && m.tiene_attr(t::INTERFACEIMPL, *f, "TupleElementNamesAttribute") {
                return sin_interrogante(tp.con(i, &Anot::de(m, t::INTERFACEIMPL, *f, 0)));
            }
        }
        tp.tipo(i)
    }

    fn mods_metodo(&self, d: u32, f: u32) -> String {
        let m = self.m;
        let fl = m.meta.celda(t::METHOD, f, 2);
        let interfaz = m.info_def(d).clase == Clase::Interfaz;
        let mut s = String::new();
        if fl & 0x10 != 0 {
            s.push_str("static ");
        }
        if interfaz {
            if fl & 0x400 != 0 {
                return if fl & 0x10 != 0 { format!("{s}abstract ") } else { s };
            }
            if fl & 0x40 != 0 && fl & 0x10 != 0 {
                s.push_str("virtual ");
            } else if fl & 0x40 != 0 && fl & 0x20 != 0 {
                s.push_str("sealed ");
            }
            return s;
        }
        // Privado y virtual a la vez (los `WithEvents` de VB): nadie puede redefinirlo.
        if fl & 0x40 != 0 && fl & 0x10 == 0 && !(fl & 7 == 1 && fl & 0x500 == 0x100) {
            let nuevo = fl & 0x100 != 0 && !m.tiene_attr(t::METHOD, f, "PreserveBaseOverridesAttribute");
            let final_ = fl & 0x20 != 0;
            let abst = fl & 0x400 != 0;
            let valor = m.nom_def(d).valor == Some(true);
            match (nuevo, abst) {
                (true, true) => s.push_str("abstract "),
                (true, false) if !final_ => s.push_str("virtual "),
                (true, false) => {}
                // F# y otros reutilizan la ranura aunque no haya nada que redefinir.
                (false, _) if m.redefinido(f).is_err_and(|seguro| seguro) => s.push_str(if abst { "abstract " } else if final_ || valor || fl & 7 == 1 { "" } else { "virtual " }),
                (false, true) => s.push_str("abstract override "),
                (false, false) => s.push_str(if final_ && !valor { "sealed override " } else { "override " }),
            }
        }
        s
    }

    fn fallo(&self, f: u32, e: &str) -> String {
        if e == crate::formas::SIN_IL {
            return format!("// {e}: no hay cuerpo que decompilar.\n#error Método sin IL\n");
        }
        format!("// Leviathan no pudo traducir este método: {}\n{}#error Método sin traducir\n", e.replace('\n', " "), desensamblar(self.m, f))
    }

    /// Cuerpo de un método como bloque, o `;` si no tiene.
    fn bloque(&self, f: u32) -> String {
        match self.hechos.get(&f) {
            None => ";\n".into(),
            Some(Ok(h)) => {
                if h.texto.is_empty() { "\n{\n}\n".into() } else { format!("\n{{\n{}}}\n", sangrar(&h.texto, 1)) }
            }
            Some(Err(e)) => format!("\n{{\n{}}}\n", sangrar(&self.fallo(f, e), 1)).replace("    #error", "#error"),
        }
    }

    /// Devuelve los inicializadores de campo al principio del cuerpo del constructor.
    fn al_cuerpo(&mut self, c: u32, pre: &str) {
        let m = self.m;
        if let Some(Ok(h)) = self.hechos.get_mut(&c) {
            let mut s = String::new();
            for (f, e) in std::mem::take(&mut h.inis) {
                let n = match propiedad_auto(m, f) {
                    Some(p) => m.meta.texto(t::PROPERTY, p, 1).to_string(),
                    None => self.g.n.campo[f as usize].clone(),
                };
                s.push_str(&format!("{pre}{} = {e};\n", id(&n)));
            }
            h.vacio &= s.is_empty();
            h.inis_con_params = false;
            h.texto.insert_str(0, &s);
        }
    }

    fn asinc(&self, f: u32) -> bool {
        matches!(self.hechos.get(&f), Some(Ok(h)) if h.asinc)
    }

    /// Devuelve los parámetros del constructor primario y la llamada a la base, si los hay.
    fn miembros(&mut self, d: u32, tp: &Tipador, ctx: u8, registro: bool, o: &mut String) -> (Option<String>, Option<String>) {
        let m = self.m;
        let info = m.info_def(d);
        let interfaz = info.clase == Clase::Interfaz;
        let estructura = info.clase == Clase::Estructura;
        // Inicializadores de campos.
        let ctores: Vec<u32> = m.metodos_de(d).filter(|f| m.meta.texto(t::METHOD, *f, 3) == ".ctor" && self.hechos.contains_key(f)).collect();
        let mut inis: HashMap<u32, String> = HashMap::new();
        // Campos que se escriben primero para que sus inicializadores corran en el orden del original.
        let mut antes_que: Vec<u32> = Vec::new();
        let libre = !estructura && m.meta.celda(t::TYPEDEF, d, 0) & 0x18 == 0;
        let mut primario: Option<u32> = None;
        // Registro posicional: Deconstruct sintetizado con los mismos parámetros que un constructor.
        let mut posicionales: Vec<String> = Vec::new();
        if registro {
            let dec = m.metodos_de(d).find(|f| m.meta.texto(t::METHOD, *f, 3) == "Deconstruct" && m.tiene_attr(t::METHOD, *f, "CompilerGeneratedAttribute"));
            if let Some(x) = dec {
                let ps: Vec<Tipo> = m.firma_metodo(x).map(|f| f.params).unwrap_or_default().into_iter().map(|p| p.apuntado().cloned().unwrap_or(p)).collect();
                primario = ctores.iter().copied().find(|c| m.firma_metodo(*c).is_some_and(|f| f.params.len() == ps.len() && f.params.iter().zip(&ps).all(|(a, b)| crate::modulo::igual_tipo(a, b))) && matches!(self.hechos.get(c), Some(Ok(h)) if h.vacio && !h.cadena_this));
                if primario.is_some() {
                    posicionales = nombres_params(m, x, ps.len());
                }
            }
        }
        if !estructura || primario.is_some() {
            let con_base: Vec<u32> = ctores.iter().copied().filter(|c| matches!(self.hechos.get(c), Some(Ok(h)) if !h.cadena_this)).collect();
            if primario.is_none() && !estructura {
                let usa = con_base.iter().any(|c| matches!(self.hechos.get(c), Some(Ok(h)) if h.inis_con_params));
                if usa {
                    if let [c] = con_base.as_slice() {
                        if matches!(self.hechos.get(c), Some(Ok(h)) if h.vacio) {
                            primario = Some(*c);
                        }
                    }
                    if primario.is_none() {
                        for c in &con_base {
                            if matches!(self.hechos.get(c), Some(Ok(h)) if h.sin_base || h.movible || h.inis.is_empty()) {
                                self.al_cuerpo(*c, "this.");
                                continue;
                            }
                            self.hechos.insert(*c, Err("los inicializadores dependen de parámetros y no caben en un constructor primario".into()));
                        }
                    }
                }
            }
            let mut comunes: Option<Vec<(u32, String)>> = None;
            let mut iguales_ = true;
            for c in &con_base {
                // El constructor de copia de un registro no ejecuta inicializadores.
                if registro && m.firma_metodo(*c).is_some_and(|f| f.params.len() == 1 && f.params[0] == m.tipo_propio(d)) {
                    continue;
                }
                if let Some(Ok(h)) = self.hechos.get(c) {
                    match &comunes {
                        None => comunes = Some(h.inis.clone()),
                        Some(x) => iguales_ &= *x == h.inis,
                    }
                }
            }
            if iguales_ {
                if let Some(v) = comunes {
                    // Un campo repetido no cabe en un único inicializador.
                    let mut vistos = HashSet::new();
                    let bien = creciente(m, d, &v);
                    if v.iter().all(|x| vistos.insert(x.0)) && (bien || libre) {
                        if !bien {
                            antes_que.extend(v.iter().map(|x| x.0));
                        }
                        inis = v.into_iter().collect();
                    } else {
                        iguales_ = false;
                    }
                }
            }
            if !iguales_ {
                posicionales.clear();
                for c in &con_base {
                    if estructura || matches!(self.hechos.get(c), Some(Ok(h)) if h.sin_base) {
                        self.al_cuerpo(*c, "this.");
                    } else if matches!(self.hechos.get(c), Some(Ok(h)) if !h.inis.is_empty()) {
                        self.hechos.insert(*c, Err("inicializadores de campo distintos entre constructores".into()));
                    }
                }
                primario = None;
            }
        }
        // Constructor estático convertible en inicializadores.
        let cctor = m.metodos_de(d).find(|f| m.meta.texto(t::METHOD, *f, 3) == ".cctor");
        let mut omitir: HashSet<u32> = HashSet::new();
        let antes = m.meta.celda(t::TYPEDEF, d, 0) & 0x100000 != 0;
        if let (Some(c), true) = (cctor, antes) {
            if let Some(Ok(h)) = self.hechos.get(&c) {
                let mut vistos = HashSet::new();
                let bien = creciente(m, d, &h.inis);
                if !h.inis.is_empty() && h.inis.iter().all(|x| vistos.insert(x.0)) && (bien || libre) {
                    if !bien {
                        antes_que.extend(h.inis.iter().map(|x| x.0));
                    }
                    inis.extend(h.inis.iter().cloned());
                    omitir.insert(c);
                } else if h.vacio && h.inis.is_empty() {
                    omitir.insert(c);
                } else {
                    self.notas.push(format!("{}: el constructor estático no cabe en inicializadores; puede ejecutarse en otro momento", m.nom_def(d).completo().escape_debug()));
                }
            }
        }

        self.sin_deconstruir = registro && posicionales.is_empty();
        let devolver: Vec<u32> = cctor.into_iter().filter(|c| !omitir.contains(c)).chain(ctores.iter().copied().filter(|c| estructura && Some(*c) != primario)).collect();
        for c in devolver {
            // Los inicializadores que no caben junto a los campos vuelven al cuerpo.
            self.al_cuerpo(c, if Some(c) == cctor { "" } else { "this." });
        }

        // Campos.
        let mut hechos_campo: HashSet<u32> = HashSet::new();
        let mut eventos_escritos: HashSet<u32> = HashSet::new();
        for e in m.eventos.get(&d).cloned().unwrap_or(0..0) {
            if let Some(f) = self.evento_campo(d, e) {
                hechos_campo.insert(f);
            }
        }
        let por_miembro = self.tipo_inseguro(d) && self.hay_espera(d);
        let ini_inseguro = ctores.iter().chain(&cctor).any(|c| self.pide_inseguro(*c));
        let mut sec = String::new();
        let mut escritas: HashSet<u32> = HashSet::new();
        for f in &antes_que {
            if let Some(p) = propiedad_auto(m, *f) {
                escritas.insert(p);
                self.propiedad(d, p, tp, registro, &posicionales, &inis, &mut sec);
            } else if hechos_campo.insert(*f) {
                self.campo(d, *f, tp, ctx, inis.get(f).map(|s| s.as_str()), &mut sec);
            } else if let Some(e) = m.eventos.get(&d).cloned().unwrap_or(0..0).find(|e| self.evento_campo(d, *e) == Some(*f)) {
                eventos_escritos.insert(e);
                self.evento(d, e, tp, interfaz, &inis, &mut sec);
            }
        }
        for f in m.campos_de(d) {
            let n = m.meta.texto(t::FIELD, f, 1);
            if hechos_campo.contains(&f) || propiedad_auto(m, f).is_some() {
                continue;
            }
            if n.contains('<') && !self.ver.contains(&(t::FIELD, f)) && !inis.contains_key(&f) {
                continue;
            }
            let ini = sec.len();
            self.campo(d, f, tp, ctx, inis.get(&f).map(|s| s.as_str()), &mut sec);
            let puntero = m.tiene_attr(t::FIELD, f, "FixedBufferAttribute") || m.tipo_campo(f).alguno(&mut |x| matches!(x, Tipo::Ptr(_) | Tipo::Func(_)));
            if por_miembro && (puntero || inis.contains_key(&f) && ini_inseguro) {
                Self::poner_inseguro(&mut sec, ini);
            }
        }
        o.push_str(&sec);
        // Eventos.
        for e in m.eventos.get(&d).cloned().unwrap_or(0..0) {
            if !eventos_escritos.contains(&e) {
                self.evento(d, e, tp, interfaz, &inis, o);
            }
        }
        // Constructores.
        let orden: Vec<u32> = cctor.into_iter().filter(|c| !omitir.contains(c) && self.hechos.contains_key(c)).chain(ctores.iter().copied()).collect();
        for c in orden {
            if Some(c) == primario || (registro && self.saltar(c)) {
                continue;
            }
            let estatico = Some(c) == cctor;
            let fl = m.meta.celda(t::METHOD, c, 2);
            let firma = m.firma_metodo(c).unwrap_or_default();
            let trivial = matches!(self.hechos.get(&c), Some(Ok(h)) if h.vacio && h.cadena.is_none());
            if let (false, false, true, [_]) = (estatico, estructura, trivial, ctores.as_slice()) {
                let normal = if m.meta.celda(t::TYPEDEF, d, 0) & 0x80 != 0 { 4 } else { 6 };
                if firma.params.is_empty() && fl & 7 == normal && self.atributos(tp, t::METHOD, c, "").is_empty() && !registro {
                    continue;
                }
            }
            let ini = o.len();
            o.push('\n');
            for a in self.atributos(tp, t::METHOD, c, "") {
                o.push_str(&a);
                o.push('\n');
            }
            let nombre = id(&self.g.n.tipo[d as usize]);
            let ps = self.firma(tp, c, &firma, contexto_nulos(m, d, c), false, &[]).1;
            let cad = match self.hechos.get(&c) {
                Some(Ok(h)) => h.cadena.clone().map_or(String::new(), |s| format!(" : {s}")),
                _ => String::new(),
            };
            let ext = if self.hechos.contains_key(&c) { "" } else { "extern " };
            o.push_str(&if estatico { format!("static {nombre}()") } else { format!("{}{ext}{nombre}({ps}){cad}", Self::acceso(fl)) });
            o.push_str(&self.bloque(c));
            if por_miembro && (usa_puntero(&firma) || self.pide_inseguro(c)) {
                Self::poner_inseguro(o, ini);
            }
        }
        // Propiedades.
        for p in m.propiedades.get(&d).cloned().unwrap_or(0..0) {
            if !escritas.contains(&p) {
                let ini = o.len();
                self.propiedad(d, p, tp, registro, &posicionales, &inis, o);
                if por_miembro && o.len() > ini && (m.firma_propiedad(p).is_some_and(|f| usa_puntero(&f)) || m.accesores.iter().any(|(f, a)| a.1 == t::PROPERTY && a.2 == p && self.pide_inseguro(*f))) {
                    Self::poner_inseguro(o, ini);
                }
            }
        }
        // Métodos.
        for f in m.metodos_de(d) {
            let n = m.meta.texto(t::METHOD, f, 3);
            if n == ".ctor" || n == ".cctor" || (m.accesores.get(&f).is_some_and(|a| a.0 != Accesor::Otro) && !self.accesor_suelto(f)) || self.saltar(f) || !self.ver.contains(&(t::METHOD, f)) {
                continue;
            }
            if registro && n == "<Clone>$" {
                continue;
            }
            if m.sueltos().contains_key(&f) {
                self.propiedad_suelta(d, f, o);
                continue;
            }
            let ini = o.len();
            self.metodo(d, f, o);
            if por_miembro && (m.firma_metodo(f).is_some_and(|s| usa_puntero(&s)) || self.pide_inseguro(f)) {
                Self::poner_inseguro(o, ini);
            }
        }
        self.puentes(d, tp, o);
        // Tipos anidados.
        for h in &m.hijos[d as usize] {
            if self.ver.contains(&(t::TYPEDEF, *h)) && !m.nom_def(*h).nombre.ends_with("e__FixedBuffer") {
                o.push('\n');
                self.tipo(*h, 0, o);
            }
        }
        let mut cab = None;
        let mut base = None;
        if let Some(c) = primario {
            let firma = m.firma_metodo(c).unwrap_or_default();
            for a in self.atributos(tp, t::METHOD, c, "method: ") {
                self.at_primario.push_str(&a);
                self.at_primario.push('\n');
            }
            cab = Some(self.firma(tp, c, &firma, contexto_nulos(m, d, c), false, &[]).1);
            if let Some(Ok(h)) = self.hechos.get(&c) {
                base = h.cadena.as_ref().map(|s| s.trim_start_matches("base").to_string());
            }
        }
        (cab, base)
    }

    /// Propiedad o evento formado con métodos `get_X`/`set_X` que no lo dicen en los metadatos.
    fn propiedad_suelta(&mut self, d: u32, f: u32, o: &mut String) {
        let m = self.m;
        let (ac, nombre) = m.sueltos()[&f].clone();
        let previo = |x: u32| {
            let n = m.meta.texto(t::METHOD, x, 3);
            n.len() - n.rsplit('.').next().unwrap_or(n).len()
        };
        let evento = matches!(ac, Accesor::Add | Accesor::Remove);
        let prefijo = &m.meta.texto(t::METHOD, f, 3)[..previo(f)];
        let n_idx = |x: u32, k: Accesor| m.firma_metodo(x).map_or(0, |s| s.params.len() - (k != Accesor::Get) as usize);
        let grupo: Vec<(u32, Accesor)> = m.metodos_de(d).filter_map(|x| m.sueltos().get(&x).map(|s| (x, s))).filter(|(x, s)| s.1 == nombre && matches!(s.0, Accesor::Add | Accesor::Remove) == evento && &m.meta.texto(t::METHOD, *x, 3)[..previo(*x)] == prefijo && n_idx(*x, s.0) == n_idx(f, ac)).map(|(x, s)| (x, s.0)).collect();
        if grupo.first().is_none_or(|x| x.0 != f) {
            return; // Ya escrita con el primero.
        }
        let tp = self.tipador(d, f);
        let Some(mut firma) = m.firma_metodo(f) else { return };
        let ctx = contexto_nulos(m, d, f);
        let fl = m.meta.celda(t::METHOD, f, 2);
        let ti = if ac == Accesor::Get { firma.ret.clone() } else { firma.params.pop().unwrap_or(Tipo::Desconocido) };
        let idx = if firma.params.is_empty() || evento { None } else { Some(self.firma(&tp, f, &firma, ctx, false, &[]).1) };
        let nombre = idx.map_or_else(|| id(&nombre), |ps| format!("this[{ps}]"));
        let ev = if evento { "event " } else { "" };
        let mut s = match self.explicita(d, f) {
            Some((i, _)) => format!("\n{}{ev}{} {}.{nombre}", if fl & 0x10 != 0 { "static " } else { "" }, tp.tipo(&ti), self.prefijo_explicito(&tp, d, &i)),
            None => format!("\n{}{}{ev}{} {nombre}", Self::acceso(fl), self.mods_metodo(d, f), tp.tipo(&ti)),
        };
        s.push_str("\n{\n");
        for (x, k) in grupo {
            let mut c = String::new();
            for a in self.atributos(&tp, t::METHOD, x, "") {
                c.push_str(&a);
                c.push('\n');
            }
            let init = m.firma_metodo(x).is_some_and(|s| matches!(&s.ret, Tipo::Mod(_, n, _) if &*n.nombre == "IsExternalInit"));
            let ini = marca_init(m, x);
            c.push_str(match k {
                Accesor::Get => "get",
                Accesor::Add => "add",
                Accesor::Remove => "remove",
                _ if init => &ini,
                _ => "set",
            });
            if self.hechos.contains_key(&x) {
                c.push_str(&self.bloque(x));
            } else {
                c.push_str(";\n");
            }
            s.push_str(&sangrar(&c, 1));
        }
        s.push_str("}\n");
        o.push_str(&s);
    }

    /// Miembros explícitos que solo llaman al cuerpo asociado en los metadatos.
    fn puentes(&mut self, d: u32, tp: &Tipador, o: &mut String) {
        let m = self.m;
        let me = &m.meta;
        let lista = m.puentes(d);
        // Propiedades y eventos: cabecera y accesores.
        let mut grupos: Vec<(String, Vec<String>)> = Vec::new();
        for (f, r) in &lista {
            let f = *f;
            let Some(firma) = m.firma_metodo(f) else { continue };
            let est = if me.celda(t::METHOD, f, 2) & 0x10 != 0 { "static " } else { "" };
            let inter = self.prefijo_explicito(tp, d, &r.decl);
            let nombre_r = if r.def != 0 { self.g.n.metodo[r.def as usize].clone() } else { r.nombre.to_string() };
            let ctx = contexto_nulos(m, d, f);
            let tpm = self.tipador(d, f);
            let n = firma.params.len();
            let nombres: Vec<String> = nombres_params(m, f, n).iter().map(|x| id(x)).collect();
            let modos = m.modos_def(f, &firma).0;
            let arg = |i: usize| match modos.get(i) {
                Some(Modo::Ref) => format!("ref {}", nombres[i]),
                Some(Modo::Out) => format!("out {}", nombres[i]),
                Some(Modo::In | Modo::RefLectura) => format!("in {}", nombres[i]),
                _ => nombres[i].clone(),
            };
            // Cómo se escribe la llamada al cuerpo.
            let quien = if est.is_empty() { "this".to_string() } else { id(&self.g.n.tipo[d as usize]) };
            let propio = m.accesores.get(&f).copied().filter(|a| a.0 != Accesor::Otro && !self.accesor_suelto(f));
            let g = self.genericos(&tpm, t::METHOD, f, 0, ctx, false).0;
            let args: Vec<String> = (0..n).map(arg).collect();
            let ref_ = if firma.ret.pelado().es_ref() { "ref " } else { "" };
            let base = match (&propio, m.explicita(f)) {
                (_, Some((i, _))) => format!("(({}){quien})", tp.tipo(&i)),
                _ => quien.clone(),
            };
            let llamada = match propio {
                Some((k @ (Accesor::Get | Accesor::Set), _, p)) => {
                    let corto = me.texto(t::PROPERTY, p, 1);
                    let corto = id(corto.rsplit('.').next().unwrap_or(corto));
                    let idx = if k == Accesor::Set { n.saturating_sub(1) } else { n };
                    let l = if idx == 0 { format!("{base}.{corto}") } else { format!("{base}[{}]", args[..idx].join(", ")) };
                    if k == Accesor::Set { format!("{l} = value") } else { format!("{ref_}{l}") }
                }
                Some((k @ (Accesor::Add | Accesor::Remove), _, e)) => {
                    let corto = me.texto(t::EVENT, e, 1);
                    format!("{base}.{} {} value", id(corto.rsplit('.').next().unwrap_or(corto)), if k == Accesor::Add { "+=" } else { "-=" })
                }
                _ => {
                    let nb = match m.explicita(f) {
                        Some((_, x)) => x,
                        None => self.g.n.metodo[f as usize].clone(),
                    };
                    format!("{ref_}{base}.{}{g}({})", id(&nb), args.join(", "))
                }
            };
            // Qué miembro de la interfaz es: por su definición, o por el prefijo si es de otro ensamblado.
            let de_i = if r.def != 0 { m.accesores.get(&r.def).copied().filter(|a| a.0 != Accesor::Otro && !self.accesor_suelto(r.def)) } else { None };
            let ext = |p: &str| r.def == 0 && propio.is_some() && r.nombre.starts_with(p);
            let clase = match de_i {
                Some((a, ..)) => Some(a),
                None if ext("get_") => Some(Accesor::Get),
                None if ext("set_") => Some(Accesor::Set),
                None if ext("add_") => Some(Accesor::Add),
                None if ext("remove_") => Some(Accesor::Remove),
                _ => None,
            };
            let Some(clase) = clase else {
                let (rt, ps) = self.firma(&tpm, f, &firma, ctx, false, &[]);
                o.push_str(&format!("\n{est}{rt} {inter}.{}{g}({ps}) => {llamada};\n", id(&nombre_r)));
                continue;
            };
            let miembro = match de_i {
                Some((_, tb, x)) => {
                    let s = me.texto(tb, x, 1);
                    s.rsplit('.').next().unwrap_or(s).to_string()
                }
                None => r.nombre.split_once('_').map_or(String::new(), |x| x.1.to_string()),
            };
            let (cab, k) = match clase {
                Accesor::Add | Accesor::Remove => {
                    let ti = firma.params.last().map_or(String::new(), |x| tpm.tipo(x));
                    (format!("{est}event {ti} {inter}.{}", id(&miembro)), if clase == Accesor::Add { "add" } else { "remove" })
                }
                _ => {
                    let set = clase == Accesor::Set;
                    let ti = if set { firma.params.last().map_or(String::new(), |x| tpm.tipo(x)) } else { tpm.tipo(&firma.ret) };
                    let idx = if set { n.saturating_sub(1) } else { n };
                    let mut fm = firma.clone();
                    fm.params.truncate(idx);
                    let nom = if idx == 0 { id(&miembro) } else { format!("this[{}]", self.firma(&tpm, f, &fm, ctx, false, &[]).1) };
                    let init = matches!(&firma.ret, Tipo::Mod(_, n, _) if &*n.nombre == "IsExternalInit");
                    (format!("{est}{ti} {inter}.{nom}"), if !set { "get" } else if init { "init" } else { "set" })
                }
            };
            let linea = format!("{k} => {llamada};");
            match grupos.iter_mut().find(|x| x.0 == cab) {
                Some(x) => x.1.push(linea),
                None => grupos.push((cab, vec![linea])),
            }
        }
        for (cab, l) in grupos {
            o.push_str(&format!("\n{cab} {{ {} }}\n", l.join(" ")));
        }
    }

    /// Accesor que no se puede escribir como propiedad (con parámetros y sin ser el indizador).
    fn accesor_suelto(&self, f: u32) -> bool {
        let m = self.m;
        match m.accesores.get(&f) {
            Some((_, t::PROPERTY, p)) => self.con_nombre_y_parametros(m.duenio_metodo[f as usize], *p),
            _ => false,
        }
    }
    fn con_nombre_y_parametros(&self, d: u32, p: u32) -> bool {
        let m = self.m;
        let n = m.meta.texto(t::PROPERTY, p, 1);
        let con = m.firma_propiedad(p).is_some_and(|f| !f.params.is_empty());
        let ult = n.rsplit('.').next().unwrap_or(n);
        con && crate::importar::indizador(m, &m.tipo_propio(d)).as_deref() != Some(n) && !(n.contains('.') && matches!(ult, "Item" | "this[]"))
    }

    fn campo(&mut self, d: u32, f: u32, tp: &Tipador, ctx: u8, ini: Option<&str>, o: &mut String) {
        let m = self.m;
        let me = &m.meta;
        let fl = me.celda(t::FIELD, f, 0);
        for a in self.atributos(tp, t::FIELD, f, "") {
            o.push_str(&a);
            o.push('\n');
        }
        if me.celda(t::TYPEDEF, d, 0) & 0x18 == 0x10 && fl & 0x10 == 0 {
            if let Some(x) = (1..=me.filas(t::FIELDLAYOUT)).find(|x| me.celda(t::FIELDLAYOUT, *x, 1) == f) {
                o.push_str(&format!("[{}({})]\n", self.interop(tp, "FieldOffset"), me.celda(t::FIELDLAYOUT, x, 0)));
            }
        }
        if fl & 0x80 != 0 {
            o.push_str(&format!("[{}]\n", tp.tipo(&crate::modulo::tipo_system("NonSerializedAttribute"))).replace("Attribute]", "]"));
        }
        if fl & 0x1000 != 0 {
            if let Some(x) = self.marshal(tp, t::FIELD, f, "") {
                o.push_str(&x);
                o.push('\n');
            }
        }
        let ti = m.tipo_campo(f);
        let a = Anot::de(m, t::FIELD, f, ctx);
        let nombre = id(&self.g.n.campo[f as usize]);
        let mut mods = String::from(Self::acceso(fl));
        if m.tiene_attr(t::FIELD, f, "RequiredMemberAttribute") {
            mods.push_str("required ");
        }
        if let Some(x) = m.attr(t::FIELD, f, "FixedBufferAttribute") {
            if let [ValorAttr::Tipo(Some(e)), ValorAttr::Entero(_, n)] = x.fijos.as_slice() {
                self.inseguro = true;
                o.push_str(&format!("{mods}fixed {} {nombre}[{n}];\n", tp.tipo(e)));
                return;
            }
        }
        if fl & 0x40 != 0 {
            if let Some(c) = m.constantes.get(&(t::FIELD, f)) {
                o.push_str(&format!("{mods}const {} {nombre} = {};\n", tp.con(&ti, &a), self.constante(tp, *c, &ti)));
                return;
            }
        }
        if fl & 0x10 != 0 {
            mods.push_str("static ");
        }
        if fl & 0x20 != 0 {
            mods.push_str(&format!("\u{6}c{f}\u{7}"));
        }
        if matches!(&ti, Tipo::Mod(true, n, _) if &*n.nombre == "IsVolatile") {
            mods.push_str("volatile ");
        }
        let mut tx = tp.con(&ti, &a);
        if ti.pelado().es_ref() && m.tiene_attr(t::FIELD, f, "IsReadOnlyAttribute") {
            tx = tx.replacen("ref ", "ref readonly ", 1);
        }
        if m.rva_campo.contains_key(&f) {
            self.notas.push(format!("{}::{}: datos estáticos incrustados sin equivalente en C#", m.nom_def(d).completo().escape_debug(), nombre));
        }
        o.push_str(&format!("{mods}{tx} {nombre}{};\n", ini.map_or(String::new(), |s| format!(" = {s}"))));
    }

    fn evento(&mut self, d: u32, e: u32, tp: &Tipador, interfaz: bool, inis: &HashMap<u32, String>, o: &mut String) {
        let m = self.m;
        let acc = accesores(m, t::EVENT, e).to_vec();
        let Some((_, principal)) = acc.first().copied() else { return };
        let fl = m.meta.celda(t::METHOD, principal, 2);
        o.push('\n');
        for a in self.atributos(tp, t::EVENT, e, "") {
            o.push_str(&a);
            o.push('\n');
        }
        let (tb, f) = m.meta.codificada(t::EVENT, e, 2);
        let ti = m.tipo_de(tb, f, 0);
        let mut a = Anot::de(m, t::EVENT, e, contexto_nulos(m, d, 0));
        if let Some(c) = self.evento_campo(d, e) {
            a = Anot::de(m, t::FIELD, c, contexto_nulos(m, d, 0));
        }
        let tx = tp.con(&ti, &a);
        let exp = self.explicita(d, principal);
        let nombre = id(m.meta.texto(t::EVENT, e, 1).rsplit('.').next().unwrap_or(""));
        let (mods, nombre) = match &exp {
            Some((i, _)) => (String::new(), format!("{}.{nombre}", tp.tipo(i))),
            None => (format!("{}{}", if interfaz && fl & 7 == 6 { "" } else { Self::acceso(fl) }, self.mods_metodo(d, principal)), nombre),
        };
        let campo = self.evento_campo(d, e);
        if campo.is_some() || !self.hechos.contains_key(&principal) {
            for (x, dest) in acc.iter().take(1).map(|x| (x.1, "method: ")) {
                for a in self.atributos(tp, t::METHOD, x, dest) {
                    o.push_str(&a);
                    o.push('\n');
                }
            }
            let ini = campo.and_then(|c| inis.get(&c)).map_or(String::new(), |s| format!(" = {s}"));
            o.push_str(&format!("{mods}event {tx} {nombre}{ini};\n"));
            return;
        }
        let mut s = format!("{mods}event {tx} {nombre}\n{{\n");
        for (k, x) in acc {
            let p = match k {
                Accesor::Add => "add",
                Accesor::Remove => "remove",
                _ => continue,
            };
            for a in self.atributos(tp, t::METHOD, x, "") {
                s.push_str(&format!("    {a}\n"));
            }
            s.push_str(&sangrar(&format!("{p}{}", self.bloque(x)), 1));
        }
        s.push_str("}\n");
        o.push_str(&s);
    }

    fn propiedad(&mut self, d: u32, p: u32, tp: &Tipador, registro: bool, pos: &[String], inis: &HashMap<u32, String>, o: &mut String) {
        let m = self.m;
        let mut acc: Vec<(Accesor, u32)> = accesores(m, t::PROPERTY, p).iter().copied().filter(|a| matches!(a.0, Accesor::Get | Accesor::Set)).collect();
        acc.sort_by_key(|a| a.0 == Accesor::Set);
        if acc.is_empty() || self.con_nombre_y_parametros(d, p) {
            return;
        }
        let crudo = m.meta.texto(t::PROPERTY, p, 1);
        if registro && crudo == "EqualityContract" && self.saltar(acc[0].1) {
            return;
        }
        let Some(firma) = m.firma_propiedad(p) else { return };
        let respaldo = campo_respaldo(m, d, p);
        let auto = respaldo.is_some() && es_auto(m, p);
        let interfaz = m.info_def(d).clase == Clase::Interfaz;
        let abre = |f: u32| m.meta.celda(t::METHOD, f, 2) & 7;
        // Orden de apertura: público > protected internal > internal/protected > private protected > private.
        let rango = |a: u32| match a {
            6 => 5,
            5 => 4,
            3 | 4 => 3,
            2 => 2,
            _ => 1,
        };
        let es_init = |f: u32| m.firma_metodo(f).is_some_and(|s| matches!(&s.ret, Tipo::Mod(_, n, _) if &*n.nombre == "IsExternalInit"));
        if auto && pos.iter().any(|x| x == &sanear(crudo)) && acc.len() == 2 && acc.iter().all(|a| abre(a.1) == 6) && m.filas_attr(t::PROPERTY, p).iter().all(|a| m.nombre_attr(*a).1.starts_with("Nullable") || m.nombre_attr(*a).1.starts_with("Tuple") || m.nombre_attr(*a).1.starts_with("Dynamic")) {
            let lectura = m.nom_def(d).valor == Some(true) && !m.tiene_attr(t::TYPEDEF, d, "IsReadOnlyAttribute");
            if es_init(acc[1].1) != lectura && respaldo.and_then(|c| inis.get(&c)).is_some_and(|s| *s == id(crudo)) && m.meta.celda(t::METHOD, acc[0].1, 2) & 0x40 == 0 {
                return; // La genera el propio registro.
            }
        }
        let mayor = acc.iter().copied().max_by_key(|a| rango(abre(a.1))).unwrap();
        let mut s = String::from("\n");
        for a in self.atributos(tp, t::PROPERTY, p, "") {
            s.push_str(&a);
            s.push('\n');
        }
        if let (true, Some(c)) = (auto, respaldo) {
            for a in self.atributos(tp, t::FIELD, c, "field: ") {
                if !a.contains("DebuggerBrowsable") {
                    s.push_str(&a);
                    s.push('\n');
                }
            }
        }
        let ctx = contexto_nulos(m, d, 0);
        let mut a = Anot::de(m, t::PROPERTY, p, ctx);
        a.contexto = ctx;
        let mut tx = tp.con(&firma.ret, &a);
        if firma.ret.pelado().es_ref() && (es_in(&firma.ret) || m.tiene_attr(t::PROPERTY, p, "IsReadOnlyAttribute")) {
            tx = tx.replacen("ref ", "ref readonly ", 1);
        }
        let exp = self.explicita(d, acc[0].1);
        let corto = crudo.rsplit('.').next().unwrap_or(crudo);
        let mut nombre = id(corto);
        if !firma.params.is_empty() {
            let (x, k) = acc[0];
            let fm = m.firma_metodo(k).unwrap_or_default();
            let mut fm2 = fm.clone();
            if x == Accesor::Set {
                fm2.params.pop();
            }
            let todos = self.firma(tp, k, &fm2, contexto_nulos(m, d, k), false, &[]).1;
            nombre = format!("this[{todos}]");
            if corto != "Item" && exp.is_none() {
                s.push_str(&format!("[{}({})]\n", tp.tipo(&crate::modulo::tipo_ext("System.Runtime.CompilerServices", "IndexerName")), cadena(&corto.encode_utf16().collect::<Vec<_>>())));
            }
        }
        let req = if m.tiene_attr(t::PROPERTY, p, "RequiredMemberAttribute") { "required " } else { "" };
        // `readonly` va en la propiedad cuando solo hay un accesor.
        let lectura = |f: u32| m.tiene_attr(t::METHOD, f, "IsReadOnlyAttribute") && !auto && !m.tiene_attr(t::TYPEDEF, d, "IsReadOnlyAttribute");
        let req = if acc.len() == 1 && lectura(acc[0].1) { "readonly " } else { req };
        match &exp {
            Some((i, _)) => s.push_str(&format!("{}{tx} {}.{nombre}", if m.meta.celda(t::METHOD, acc[0].1, 2) & 0x10 != 0 { "static " } else { "" }, self.prefijo_explicito(tp, d, i))),
            None => {
                let ac = if interfaz && abre(mayor.1) == 6 { "" } else { Self::acceso(abre(mayor.1)) };
                s.push_str(&format!("{ac}{req}{}{tx} {nombre}", self.mods_metodo(d, mayor.1)));
            }
        }
        // Forma compacta para las que no tienen cuerpo.
        let sin_cuerpo = auto || acc.iter().all(|a| !self.hechos.contains_key(&a.1));
        let mut partes = Vec::new();
        for (k, f) in &acc {
            let mut c = String::new();
            for x in self.atributos(tp, t::METHOD, *f, "") {
                c.push_str(&x);
                c.push(if sin_cuerpo { ' ' } else { '\n' });
            }
            if exp.is_none() && abre(*f) != abre(mayor.1) {
                c.push_str(Self::acceso(abre(*f)));
            }
            if acc.len() > 1 && lectura(*f) {
                c.push_str("readonly ");
            }
            let ini = marca_init(m, *f);
            c.push_str(match k {
                Accesor::Get => "get",
                _ if es_init(*f) => &ini,
                _ => "set",
            });
            if sin_cuerpo {
                c.push(';');
            } else {
                c.push_str(&self.bloque(*f));
            }
            partes.push(c);
        }
        if sin_cuerpo {
            s.push_str(&format!(" {{ {} }}", partes.join(" ")));
            if let Some(v) = respaldo.filter(|_| auto).and_then(|c| inis.get(&c)) {
                s.push_str(&format!(" = {v};"));
            }
            s.push('\n');
        } else {
            s.push_str("\n{\n");
            partes.iter().for_each(|x| s.push_str(&sangrar(x, 1)));
            s.push_str("}\n");
        }
        o.push_str(&s);
    }

    fn metodo(&mut self, d: u32, f: u32, o: &mut String) {
        let m = self.m;
        let me = &m.meta;
        let fl = me.celda(t::METHOD, f, 2);
        let Some(firma) = m.firma_metodo(f) else {
            self.notas.push(format!("firma ilegible en {}", me.texto(t::METHOD, f, 3).escape_debug()));
            o.push_str(&format!("\n// método con firma ilegible: {}\n", me.texto(t::METHOD, f, 3).escape_debug()));
            return;
        };
        let tp = self.tipador(d, f);
        let ctx = contexto_nulos(m, d, f);
        o.push('\n');
        for a in self.atributos(&tp, t::METHOD, f, "") {
            o.push_str(&a);
            o.push('\n');
        }
        let ret0 = m.filas_param(f, firma.params.len())[0];
        for a in self.atributos(&tp, t::PARAM, ret0, "return: ") {
            o.push_str(&a);
            o.push('\n');
        }
        if me.celda(t::PARAM, ret0, 0) & 0x2000 != 0 {
            if let Some(a) = self.marshal(&tp, t::PARAM, ret0, "return: ") {
                o.push_str(&a);
                o.push('\n');
            }
        }
        let impl_ = me.celda(t::METHOD, f, 1);
        if impl_ & !0x1080 & !3 != 0 && fl & 0x2000 == 0 || impl_ & 0x1000 != 0 {
            let k = self.nombre_impl(&tp);
            o.push_str(&format!("[{}(({k}){})]\n", tp.tipo(&crate::modulo::tipo_ext("System.Runtime.CompilerServices", "MethodImpl")), impl_ & !3));
        }
        let mut extra = "";
        if fl & 0x2000 != 0 {
            if let Some(x) = (1..=me.filas(t::IMPLMAP)).find(|x| me.codificada(t::IMPLMAP, *x, 1) == (t::METHOD, f)) {
                let pf = me.celda(t::IMPLMAP, x, 0);
                let dll = me.texto(t::MODULEREF, me.celda(t::IMPLMAP, x, 3), 0);
                let ent = me.texto(t::IMPLMAP, x, 2);
                let mut a = vec![cadena(&dll.encode_utf16().collect::<Vec<_>>())];
                if ent != me.texto(t::METHOD, f, 3) {
                    a.push(format!("EntryPoint = {}", cadena(&ent.encode_utf16().collect::<Vec<_>>())));
                }
                match pf & 6 {
                    2 => a.push(format!("CharSet = {}.Ansi", self.interop(&tp, "CharSet"))),
                    4 => a.push(format!("CharSet = {}.Unicode", self.interop(&tp, "CharSet"))),
                    6 => a.push(format!("CharSet = {}.Auto", self.interop(&tp, "CharSet"))),
                    _ => {}
                }
                if pf & 1 != 0 {
                    a.push("ExactSpelling = true".into());
                }
                if pf & 0x40 != 0 {
                    a.push("SetLastError = true".into());
                }
                if impl_ & 0x80 == 0 {
                    a.push("PreserveSig = false".into());
                }
                match pf & 0x700 {
                    0x200 => a.push(format!("CallingConvention = {}.Cdecl", self.interop(&tp, "CallingConvention"))),
                    0x300 => a.push(format!("CallingConvention = {}.StdCall", self.interop(&tp, "CallingConvention"))),
                    0x400 => a.push(format!("CallingConvention = {}.ThisCall", self.interop(&tp, "CallingConvention"))),
                    0x500 => a.push(format!("CallingConvention = {}.FastCall", self.interop(&tp, "CallingConvention"))),
                    _ => {}
                }
                if pf & 0x30 != 0 {
                    a.push(format!("BestFitMapping = {}", pf & 0x10 != 0));
                }
                if pf & 0x3000 != 0 {
                    a.push(format!("ThrowOnUnmappableChar = {}", pf & 0x1000 != 0));
                }
                o.push_str(&format!("[{}({})]\n", self.interop(&tp, "DllImport"), a.join(", ")));
            }
        }
        if !self.hechos.contains_key(&f) && fl & 0x400 == 0 {
            extra = "extern ";
        }
        let crudo = me.texto(t::METHOD, f, 3);
        let exp = self.explicita(d, f);
        let ext = fl & 0x10 != 0 && m.tiene_attr(t::METHOD, f, "ExtensionAttribute") && m.padre[d as usize] == 0;
        let hereda = exp.is_some() || (fl & 0x140 == 0x40 && fl & 0x10 == 0);
        let (gs, rs) = self.genericos(&tp, t::METHOD, f, 0, ctx, !hereda);
        let (r, ps) = self.firma(&tp, f, &firma, ctx, ext, &[]);
        let mut rs = rs;
        if hereda {
            // `T?` al redefinir necesita decir de qué clase es `T`.
            for (i, g) in m.genericos(t::METHOD, f).iter().enumerate() {
                let fl = m.meta.celda(t::GENERICPARAM, *g, 1);
                let marca = format!("{}?", tp.gm[i]);
                let dentro = |s: &str| s.match_indices(&marca).any(|(k, _)| !s[..k].ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == '@'));
                if fl & 8 == 0 && (dentro(&r) || dentro(&ps)) {
                    rs.push_str(&format!(" where {} : {}", tp.gm[i], if fl & 4 != 0 { "class" } else { "default" }));
                }
            }
        }
        let asinc = if self.asinc(f) { "async " } else { "" };
        let lectura = if m.nom_def(d).valor == Some(true) && m.tiene_attr(t::METHOD, f, "IsReadOnlyAttribute") && !m.tiene_attr(t::TYPEDEF, d, "IsReadOnlyAttribute") { "readonly " } else { "" };
        let interfaz = m.info_def(d).clase == Clase::Interfaz;
        // Una función local suelta puede mencionar tipos sintetizados privados.
        let ac = if interfaz && fl & 7 == 6 { "" } else if fl & 7 == 3 && m.nom_def(d).nombre.contains("DisplayClass") { "internal " } else if fl & 7 == 3 && crudo.starts_with('<') && !m.nom_def(d).nombre.contains('<') { "private " } else { Self::acceso(fl) };
        let mods = self.mods_metodo(d, f);
        if usa_puntero(&firma) {
            self.inseguro = true;
        }
        let nombre = &self.g.n.metodo[f as usize];
        // Finalizador.
        if crudo == "Finalize" && firma.params.is_empty() && fl & 0x40 != 0 && m.info_def(d).clase == Clase::Clase {
            o.push_str(&format!("~{}(){}", id(&self.g.n.tipo[d as usize]), self.bloque(f)));
            return;
        }
        if let (Some(op), true) = (operador(crudo), fl & 0x10 != 0 && fl & 0x800 != 0) {
            let chk = if crudo.starts_with("op_Checked") { "checked " } else { "" };
            let pre = match &exp {
                Some((i, _)) => format!("static {{}}{}.", tp.tipo(i)),
                None => format!("{ac}{mods}{{}}"),
            };
            let cab = match op {
                "implicit" | "explicit" => format!("{op} {}operator {chk}{r}({ps})", if let Some((i, _)) = &exp { format!("{}.", tp.tipo(i)) } else { String::new() }),
                _ if exp.is_some() => format!("{r} {}operator {chk}{op}({ps})", if let Some((i, _)) = &exp { format!("{}.", tp.tipo(i)) } else { String::new() }),
                _ => format!("{r} operator {chk}{op}({ps})"),
            };
            let pre = if exp.is_some() { "static ".to_string() } else { pre.replace("{}", "") };
            o.push_str(&format!("{pre}{extra}{cab}{}", self.bloque(f)));
            return;
        }
        let nombre = id(nombre);
        let cab = match &exp {
            Some((i, n)) => format!("{}{asinc}{extra}{r} {}.{}{gs}({ps})", if fl & 0x10 != 0 { "static " } else { "" }, self.prefijo_explicito(&tp, d, i), id(n)),
            None => format!("{ac}{mods}{lectura}{asinc}{extra}{r} {nombre}{gs}({ps})"),
        };
        o.push_str(&format!("{cab}{rs}{}", self.bloque(f)));
    }

    fn nombre_impl(&self, tp: &Tipador) -> String {
        tp.tipo(&crate::modulo::tipo_ext("System.Runtime.CompilerServices", "MethodImplOptions"))
    }
}

/// Atributos de ensamblado y módulo.
pub fn ensamblado(g: &Global, arch: &Arch) -> (String, Vec<String>) {
    let mut x = Tipos { g, m: g.m, arch, hechos: HashMap::new(), ver: HashSet::new(), notas: vec![], inseguro: false, sin_deconstruir: false, de_atributos: HashSet::new(), at_primario: String::new() };
    let tp = x.tipador(1, 0);
    let mut v = x.atributos(&tp, t::ASSEMBLY, 1, "assembly: ");
    // La versión vive en la propia tabla Assembly.
    let me = &g.m.meta;
    if me.filas(t::ASSEMBLY) > 0 {
        let n: Vec<String> = (1..5).map(|c| me.celda(t::ASSEMBLY, 1, c).to_string()).collect();
        v.push(format!("[assembly: {}(\"{}\")]", tp.tipo(&crate::modulo::tipo_ext("System.Reflection", "AssemblyVersion")), n.join(".")));
    }
    v.extend(x.atributos(&tp, t::MODULE, 1, "module: "));
    let mut s = v.join("\n");
    if !s.is_empty() {
        s.push('\n');
    }
    (s, x.notas)
}

fn decimal_attr(v: &[ValorAttr]) -> Option<String> {
    let n: Vec<i64> = v.iter().map(|x| if let ValorAttr::Entero(_, v) = x { Some(*v) } else { None }).collect::<Option<_>>()?;
    let [esc, neg, hi, mid, lo] = n.as_slice() else { return None };
    let x = (*lo as u32 as u128) | (*mid as u32 as u128) << 32 | (*hi as u32 as u128) << 64;
    Some(crate::expresiones::texto_decimal(x, *neg != 0, *esc as u32))
}

/// Los inicializadores se ejecutan en orden textual: deben ir en el orden de los campos tal como se escriben.
fn creciente(m: &Modulo, d: u32, v: &[(u32, String)]) -> bool {
    // Se escriben primero los campos, luego eventos y luego propiedades automáticas.
    let clave = |f: u32| -> (u8, u32) {
        if let Some(p) = propiedad_auto(m, f) {
            return (2, p);
        }
        let n = m.meta.texto(t::FIELD, f, 1);
        match m.eventos.get(&d).cloned().unwrap_or(0..0).find(|e| m.meta.texto(t::EVENT, *e, 1) == n) {
            Some(e) => (1, e),
            None => (0, f),
        }
    };
    // Un valor constante puede cambiar de sitio sin que se note.
    let fijo = |s: &str| !s.contains('(') && !s.contains('\u{1}') && !s.contains("new ") && !s.contains(|c: char| c.is_alphabetic() || c == '_') || s == "true" || s == "false" || s == "null" || (s.starts_with('"') && s.matches('"').count() == 2) || s.parse::<f64>().is_ok();
    let w: Vec<(u8, u32)> = v.iter().filter(|x| !fijo(&x.1)).map(|x| clave(x.0)).collect();
    w.windows(2).all(|p| p[0] < p[1])
}

fn sin_interrogante(s: String) -> String {
    s.strip_suffix('?').map(str::to_string).unwrap_or(s)
}

fn es_in(t: &Tipo) -> bool {
    match t {
        Tipo::Mod(true, n, _) => &*n.nombre == "InAttribute",
        Tipo::Ref(x) => matches!(&**x, Tipo::Mod(true, n, _) if &*n.nombre == "InAttribute"),
        _ => false,
    }
}

pub fn usa_puntero(f: &Firma) -> bool {
    let mut p = |x: &Tipo| matches!(x, Tipo::Ptr(_) | Tipo::Func(_));
    f.ret.alguno(&mut p) || f.params.iter().any(|x| x.alguno(&mut p))
}

/// Los demás nombres `op_…` (VB `Like`, F# `|>`) son para C# métodos corrientes.
pub fn operador(n: &str) -> Option<&'static str> {
    Some(match n {
        "op_Implicit" => "implicit",
        "op_Explicit" | "op_CheckedExplicit" => "explicit",
        "op_Addition" | "op_CheckedAddition" | "op_UnaryPlus" => "+",
        "op_Subtraction" | "op_CheckedSubtraction" | "op_UnaryNegation" | "op_CheckedUnaryNegation" => "-",
        "op_Multiply" | "op_CheckedMultiply" => "*",
        "op_Division" | "op_CheckedDivision" => "/",
        "op_Modulus" => "%",
        "op_BitwiseAnd" => "&",
        "op_BitwiseOr" => "|",
        "op_ExclusiveOr" => "^",
        "op_LeftShift" => "<<",
        "op_RightShift" => ">>",
        "op_UnsignedRightShift" => ">>>",
        "op_Equality" => "==",
        "op_Inequality" => "!=",
        "op_LessThan" => "<",
        "op_GreaterThan" => ">",
        "op_LessThanOrEqual" => "<=",
        "op_GreaterThanOrEqual" => ">=",
        "op_LogicalNot" => "!",
        "op_OnesComplement" => "~",
        "op_Increment" | "op_CheckedIncrement" => "++",
        "op_Decrement" | "op_CheckedDecrement" => "--",
        "op_True" => "true",
        "op_False" => "false",
        _ => return None,
    })
}
