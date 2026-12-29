//! Del árbol sintáctico al texto de Python.

use crate::ast::*;
use crate::desens;
use crate::estructura::comprension;
use crate::exec::{R, identificador};
use crate::instr::{Amb, Op};
use crate::marshal::{Codigo, Modulo, Valor};
use std::collections::{BTreeSet, HashSet};
use std::fmt::Write;

/// Resultado del análisis de un objeto de código.
pub struct Cuerpo {
    pub sts: R<Vec<St>>,
    pub usos: Usos,
}

/// Nombres cuyo ámbito hay que declarar.
#[derive(Default)]
pub struct Usos {
    pub guarda_global: BTreeSet<N>,
    pub carga_global: BTreeSet<N>,
    pub guarda_libre: BTreeSet<N>,
    pub usa_libre: BTreeSet<N>,
    pub cede: bool,
}

impl Usos {
    pub fn de(ops: &[crate::instr::Ins], c: &Codigo) -> Usos {
        let mut u = Usos::default();
        // En una clase, las comprensiones incrustadas leen los globales con LOAD_GLOBAL.
        let incrustada = c.flags & 2 == 0 && ops.iter().any(|i| matches!(i.op, Op::CargaLimpia(_)));
        for i in ops {
            match &i.op {
                Op::Yield | Op::YieldFrom | Op::GetYieldIter => u.cede = true,
                Op::Guarda(Amb::Global, n) | Op::Borra(Amb::Global, n) => {
                    u.guarda_global.insert(n.clone());
                }
                Op::Carga(Amb::Global, n) if !incrustada => {
                    u.carga_global.insert(n.clone());
                }
                Op::Carga(Amb::Deref, n) | Op::CargaDict(n) => {
                    u.usa_libre.insert(n.clone());
                }
                Op::Guarda(Amb::Deref, n) | Op::Borra(Amb::Deref, n) if c.libres.contains(n) => {
                    u.guarda_libre.insert(n.clone());
                }
                _ => {}
            }
        }
        u
    }
}

// Precedencias, de menor a mayor.
const P_NADA: u8 = 0;
const P_PRUEBA: u8 = 1;
const P_O: u8 = 2;
const P_Y: u8 = 3;
const P_NO: u8 = 4;
const P_CMP: u8 = 5;
const P_BOR: u8 = 6;
const P_XOR: u8 = 7;
const P_BAND: u8 = 8;
const P_DESP: u8 = 9;
const P_SUMA: u8 = 10;
const P_PROD: u8 = 11;
const P_UN: u8 = 12;
const P_POT: u8 = 13;
const P_AWAIT: u8 = 14;
const P_PRIM: u8 = 15;

/// Tamaño máximo del texto producido.
const LIMITE: usize = 256 << 20;
const HONDO: u32 = 700;

pub struct Impresor<'a> {
    pub m: &'a Modulo,
    pub cuerpos: &'a [Cuerpo],
    pub notas: Vec<String>,
    out: String,
    sangria: usize,
    /// Clase léxica más próxima, para deshacer los nombres privados.
    clase: Option<N>,
    /// Funciones que encierran a la actual.
    ambitos: Vec<usize>,
    codigo: usize,
    hondo: u32,
    /// Comillas que no pueden aparecer (dentro de una f-string).
    veta: Vec<char>,
    /// Total escrito, incluidos los textos intermedios.
    gastado: usize,
    pub recuperadas: usize,
    pub fallidas: usize,
}

impl<'a> Impresor<'a> {
    pub fn nuevo(m: &'a Modulo, cuerpos: &'a [Cuerpo]) -> Self {
        Impresor { m, cuerpos, notas: vec![], out: String::new(), sangria: 0, clase: None, ambitos: vec![], codigo: m.raiz, hondo: 0, veta: vec![], gastado: 0, recuperadas: 0, fallidas: 0 }
    }

    pub fn modulo(mut self) -> (String, Vec<String>, usize, usize) {
        let r = self.m.raiz;
        self.cuerpo_o_fallo(r, "módulo");
        (self.out, self.notas, self.recuperadas, self.fallidas)
    }

    // ------------------------------------------------------------------
    // Utilidades

    fn linea(&mut self, t: &str) {
        for _ in 0..self.sangria {
            self.out.push_str("    ");
        }
        self.out.push_str(t);
        self.out.push('\n');
    }

    fn n(&self, n: &str) -> R<String> {
        if let Some(c) = &self.clase {
            let c = c.trim_start_matches('_');
            if !c.is_empty() {
                if let Some(r) = n.strip_prefix('_').and_then(|x| x.strip_prefix(c)) {
                    if r.starts_with("__") && !r.ends_with("__") && !r.contains('.') {
                        return Ok(r.into());
                    }
                }
            }
        }
        if !identificador(n) {
            return Err(format!("nombre no representable en Python ({n:?})"));
        }
        Ok(n.into())
    }

    fn gasta(&mut self, n: usize) -> R<()> {
        self.gastado += n;
        if self.gastado > LIMITE { Err("salida desmesurada".into()) } else { Ok(()) }
    }

    fn cod(&self, k: usize) -> &'a Codigo {
        &self.m.codigos[k]
    }

    // ------------------------------------------------------------------
    // Cuerpos

    /// Escribe el cuerpo de un código o, si falla, su desensamblado comentado.
    fn cuerpo_o_fallo(&mut self, k: usize, que: &str) {
        let (out, sang, notas) = (self.out.len(), self.sangria, self.notas.len());
        let (cl, am, co, rec, fal) = (self.clase.clone(), self.ambitos.len(), self.codigo, self.recuperadas, self.fallidas);
        self.codigo = k;
        let r = self.cuerpo(k);
        self.codigo = co;
        match r {
            Ok(()) => self.recuperadas += 1,
            Err(e) => {
                self.out.truncate(out);
                self.sangria = sang;
                self.notas.truncate(notas);
                self.clase = cl;
                self.ambitos.truncate(am);
                self.veta.clear();
                (self.recuperadas, self.fallidas) = (rec, fal);
                self.fallo(k, que, &e);
            }
        }
    }

    fn fallo(&mut self, k: usize, que: &str, motivo: &str) {
        self.fallidas += 1;
        let c = self.cod(k);
        self.notas.push(format!("{que} «{}» (línea {}): no se pudo reconstruir ({motivo}); se muestra su desensamblado", c.cualificado, c.linea));
        self.linea(&format!("# No se pudo reconstruir este código: {motivo}."));
        self.linea("# Desensamblado:");
        for l in desens::desensambla(self.m, k) {
            self.linea(&format!("#   {l}"));
        }
        if self.hondo < HONDO && self.gastado < LIMITE {
            self.hondo += 1;
            // Los códigos anidados sí se recuperan, uno a uno.
            if c.flags & 2 != 0 {
                for n in &c.celdas {
                    // Sin esta asignación, un `nonlocal` anidado no compilaría.
                    if identificador(n) {
                        self.linea(&format!("{n} = None  # variable compartida: valor no recuperado"));
                    }
                }
            }
            let hijos: Vec<usize> = c.consts.iter().filter_map(|v| if let Valor::Codigo(h) = v { Some(*h) } else { None }).collect();
            for h in hijos {
                let d = self.cod(h);
                if d.nombre.starts_with('<') || !identificador(&d.nombre) || d.nombre.starts_with("__annotate") {
                    self.linea(&format!("# Código anidado «{}», no colocado en su sitio:", d.nombre));
                    for l in desens::desensambla(self.m, h) {
                        self.linea(&format!("#   {l}"));
                    }
                    continue;
                }
                let es_clase = d.flags & 2 == 0;
                if es_clase {
                    self.linea(&format!("class {}:  # bases no recuperadas", d.nombre));
                    self.bloque_clase(h, &d.nombre.clone());
                } else {
                    self.linea("# Decoradores y valores por defecto no recuperados.");
                    let f = Func { codigo: h, defs: vec![], defs_clave: vec![], anot: None, tipos: vec![] };
                    let nombre = d.nombre.clone();
                    if self.funcion(&[], &f, &nombre).is_err() {
                        self.linea(&format!("# función «{nombre}» no representable"));
                    }
                }
            }
            self.hondo -= 1;
        }
        if c.flags & 2 != 0 {
            self.linea("raise NotImplementedError(\"código no recuperado\")");
        } else {
            self.linea("pass");
        }
    }

    fn sentencias_de(&self, k: usize) -> R<&'a Vec<St>> {
        self.cuerpos[k].sts.as_ref().map_err(|e| e.clone())
    }

    fn cuerpo(&mut self, k: usize) -> R<()> {
        self.hondo += 1;
        if self.hondo > HONDO {
            return Err("anidamiento excesivo".into());
        }
        let c = self.cod(k);
        let es_func = c.flags & 2 != 0;
        let mut v = self.sentencias_de(k)?.clone();
        let mut doc: Option<Valor> = None;
        if es_func {
            let con = if self.m.ver >= 14 { c.flags & 0x4000000 != 0 } else { !c.nombre.starts_with('<') };
            if con {
                if let Some(d @ (Valor::Txt(_) | Valor::TxtRaro(_))) = c.consts.first() {
                    doc = Some(d.clone());
                }
            }
            cola_none(&mut v);
        } else {
            self.prepara_clase(k, &mut v)?;
            if let Some(St { s: Sent::Asigna(t, x), .. }) = v.first() {
                if let ([t], Expr::Const(d @ (Valor::Txt(_) | Valor::TxtRaro(_)))) = (&t[..], &**x) {
                    if matches!(&**t, Expr::Nombre(n) if &**n == "__doc__") {
                        doc = Some(d.clone());
                        v.remove(0);
                    }
                }
            }
        }
        let ini = self.out.len();
        if let Some(d) = doc {
            self.docstring(&d);
        }
        // Los `from __future__` van antes que cualquier declaración.
        let fut = v.iter().take_while(|s| matches!(&s.s, Sent::ImportaDe(_, m, _) if &**m == "__future__")).count();
        self.lista(&v[..fut])?;
        self.declaraciones(k)?;
        if es_func && c.flags & 0x220 != 0 && !self.cuerpos[k].usos.cede {
            // Generador cuyo único yield estaba en código inalcanzable.
            self.linea("if False:");
            self.linea("    yield");
        }
        self.lista(&v[fut..])?;
        if self.out.len() == ini && (es_func || k != self.m.raiz) {
            self.linea("pass");
        }
        self.hondo -= 1;
        self.gasta(self.out.len() - ini)
    }

    fn docstring(&mut self, d: &Valor) {
        let t = match d {
            Valor::Txt(t) => t.clone(),
            _ => {
                let s = cadena(d, '"', false);
                self.linea(&s);
                return;
            }
        };
        let mut s = String::new();
        let sangra = self.m.ver >= 13 && self.sangria > 0;
        // Sin líneas con texto tras la primera no hay sangría que el compilador retire.
        let sangra = sangra && t.split('\n').skip(1).any(|l| !l.trim_matches([' ', '\t']).is_empty());
        let mut lineas = t.split('\n').peekable();
        let mut primera = true;
        while let Some(l) = lineas.next() {
            if !primera {
                s.push('\n');
                if sangra && (!l.is_empty() || lineas.peek().is_none()) {
                    s.push_str(&"    ".repeat(self.sangria));
                }
            }
            primera = false;
            s.push_str(&escapa(l, '\u{10ffff}', true));
        }
        let mut s = s.replace("\"\"\"", "\\\"\\\"\\\"");
        if s.ends_with('"') {
            s.pop();
            s.push_str("\\\"");
        }
        // Un docstring escrito en varias líneas no debe depender de la sangría.
        self.linea(&format!("\"\"\"{s}\"\"\""));
    }

    fn declaraciones(&mut self, k: usize) -> R<()> {
        let c = self.cod(k);
        let es_func = c.flags & 2 != 0;
        let mut glob: BTreeSet<N> = BTreeSet::new();
        let mut libre: BTreeSet<N> = BTreeSet::new();
        let mut cola = vec![(k, true)];
        let mut visto = HashSet::new();
        while let Some((j, propio)) = cola.pop() {
            if !visto.insert(j) {
                continue;
            }
            let u = &self.cuerpos[j].usos;
            if propio || es_func {
                glob.extend(u.guarda_global.iter().cloned());
            }
            libre.extend(u.guarda_libre.iter().filter(|n| c.libres.contains(n)).cloned());
            if propio {
                let ajeno = |n: &N| !es_func && k != self.m.raiz || self.ambitos.iter().any(|&a| self.cod(a).flags & 2 != 0 && (self.cod(a).locales.contains(n) || self.cod(a).celdas.contains(n)));
                // Una clase usa LOAD_GLOBAL solo para nombres declarados.
                glob.extend(u.carga_global.iter().filter(|n| !n.starts_with("__conditional") && ajeno(n)).cloned());
            }
            // Las comprensiones comparten las declaraciones de su función.
            for v in &self.cod(j).consts {
                if let Valor::Codigo(h) = v {
                    if es_comp(&self.cod(*h).nombre) {
                        cola.push((*h, false));
                    }
                }
            }
        }
        if es_func && !es_comp(&c.nombre) && self.cuerpos[k].sts.is_ok() {
            // Variable libre declarada y sin usar: solo queda el `nonlocal`.
            let u = &self.cuerpos[k].usos;
            let hijos: Vec<usize> = c.consts.iter().filter_map(|v| if let Valor::Codigo(h) = v { Some(*h) } else { None }).collect();
            let de_tipo = |n: &N| self.m.codigos.iter().any(|c| c.nombre.starts_with("<generic") && c.celdas.contains(n));
            libre.extend(c.libres.iter().filter(|n| !u.usa_libre.contains(*n) && !de_tipo(n) && !hijos.iter().any(|&h| self.cod(h).libres.contains(n))).cloned());
        }
        libre.remove("__class__");
        libre.remove("__classdict__");
        for (p, l) in [("global", glob), ("nonlocal", libre)] {
            if !l.is_empty() {
                let v = l.iter().map(|n| self.n(n)).collect::<R<Vec<_>>>()?;
                self.linea(&format!("{p} {}", v.join(", ")));
            }
        }
        Ok(())
    }

    // ------------------------------------------------------------------
    // Clases y módulos

    fn prepara_clase(&mut self, k: usize, v: &mut Vec<St>) -> R<()> {
        cola_none(v);
        // Un `return` implícito dentro del último bucle equivale a salir de él.
        cola_bucle(v);
        if hay_retorno(v) {
            return Err("salida de módulo o clase sin equivalente".into());
        }
        let clase = k != self.m.raiz;
        if let Some(St { s: Sent::Return(Some(x)), .. }) = v.last() {
            match &**x {
                Expr::Asigna(t, _) if matches!(&*t[0], Expr::Nombre(n) if &**n == "__classcell__") => {
                    v.pop();
                }
                _ => return Err("retorno en el cuerpo de una clase o módulo".into()),
            }
        }
        let mut anotadas: Vec<(u32, Option<i64>, N, E)> = vec![];
        let mut i = 0;
        let mut cab = 0;
        while i < v.len() {
            let quita = match &v[i].s {
                Sent::Define(d, f, n) if d.is_empty() && &**n == "__annotate__" && self.m.ver >= 14 => match &**f {
                    Expr::Funcion(f) if self.es_anotadora(f.codigo) => {
                        anotadas = self.anotaciones_diferidas(f.codigo)?;
                        true
                    }
                    _ => false,
                },
                Sent::Asigna(t, x) if t.len() == 1 => match (&*t[0], &**x) {
                    (Expr::Nombre(n), x) => match (&**n, x) {
                        ("__module__", Expr::Nombre(m)) => clase && i == cab && &**m == "__name__",
                        ("__qualname__", Expr::Const(Valor::Txt(_))) => clase && i == cab && cab < 2 && std::mem::replace(&mut cab, 1) == 0,
                        ("__firstlineno__", Expr::Const(Valor::Ent(_))) => clase && self.m.ver >= 13 && i == 0,
                        ("__type_params__", Expr::Nombre(m)) => clase && &**m == ".type_params",
                        ("__classdict__", Expr::Interno("locals", _)) => true,
                        ("__conditional_annotations__", Expr::Conj(l)) => l.is_empty(),
                        ("__static_attributes__", _) => clase && self.m.ver >= 13 && i + 2 >= v.len(),
                        ("__classdictcell__", Expr::Nombre(m)) => &**m == "__classdict__",
                        ("__annotate__" | "__annotate_func__", Expr::Funcion(f)) if self.m.ver >= 14 && self.cod(f.codigo).nombre.starts_with("__annotate") => {
                            anotadas = self.anotaciones_diferidas(f.codigo)?;
                            true
                        }
                        _ => false,
                    },
                    _ => false,
                },
                _ => false,
            };
            if quita {
                v.remove(i);
                cab = cab.min(i);
            } else {
                i += 1;
            }
        }
        cola_none(v);
        anota_simple(v);
        if self.m.ver <= 13 {
            return Ok(());
        }
        let mut usadas = vec![false; anotadas.len()];
        anota_cond(v, &anotadas, &mut usadas, 0)?;
        for (j, (l, idx, n, a)) in anotadas.into_iter().enumerate() {
            if usadas[j] {
                continue;
            }
            if idx.is_some() {
                return Err("anotación condicional sin colocar".into());
            }
            let d = nombre(&n);
            if let Some(s) = v.iter_mut().find(|s| s.l == l && matches!(&s.s, Sent::Asigna(t, _) if t.len() == 1 && t[0] == d)) {
                if let Sent::Asigna(_, x) = &s.s {
                    s.s = Sent::Anota(d, a, Some(x.clone()));
                }
                continue;
            }
            let i = v.iter().position(|s| s.l > l).unwrap_or(v.len());
            v.insert(i, st(l, Sent::Anota(d, a, None)));
        }
        Ok(())
    }

    /// Función generada por el compilador, no una escrita con ese nombre.
    fn es_anotadora(&self, k: usize) -> bool {
        self.sentencias_de(k).is_ok_and(|v| matches!(v.first(), Some(St { s: Sent::Si(_, a, _), .. }) if es_guarda_formato(a)))
    }

    /// Anotaciones de módulo o clase de una función `__annotate__`: línea, índice condicional, nombre y expresión.
    fn anotaciones_diferidas(&self, k: usize) -> R<Vec<(u32, Option<i64>, N, E)>> {
        let mut r = vec![];
        for s in self.sentencias_de(k)? {
            let mut pon = |l: u32, i: Option<i64>, s: &Sent| -> R<()> {
                match s {
                    Sent::Agrega(c, Some(x)) => match &**c {
                        Expr::Const(Valor::Txt(n)) => {
                            r.push((l, i, n.clone(), x.clone()));
                            Ok(())
                        }
                        _ => Err("anotación extraña".into()),
                    },
                    _ => Err("anotación extraña".into()),
                }
            };
            match &s.s {
                Sent::Si(_, a, _) if es_guarda_formato(a) => {}
                Sent::Si(c, a, b) if b.is_empty() && a.len() == 1 => match &**c {
                    Expr::Cmp(i, _) => match &**i {
                        Expr::Const(Valor::Ent(i)) => pon(a[0].l, Some(*i), &a[0].s)?,
                        _ => return Err("anotación extraña".into()),
                    },
                    _ => return Err("anotación extraña".into()),
                },
                Sent::Return(Some(d)) => {
                    let Expr::Dicc(l) = &**d else { return Err("anotación extraña".into()) };
                    for (c, x) in l {
                        let Some(c) = c else { return Err("anotación extraña".into()) };
                        pon(s.l, None, &Sent::Agrega(c.clone(), Some(x.clone())))?;
                    }
                }
                x => pon(s.l, None, x)?,
            }
        }
        Ok(r)
    }

    /// Expresión que devuelve una función de evaluación diferida (cotas de tipo, alias).
    fn diferida(&self, x: &E) -> R<E> {
        let Expr::Funcion(f) = &**x else { return Err("valor diferido extraño".into()) };
        for s in self.sentencias_de(f.codigo)? {
            match &s.s {
                Sent::Si(_, a, _) if es_guarda_formato(a) => {}
                Sent::Return(Some(x)) => return Ok(x.clone()),
                _ => break,
            }
        }
        Err("valor diferido extraño".into())
    }

    fn param_tipo(&self, x: &E) -> R<ParamTipo> {
        match &**x {
            Expr::Asigna(_, y) => self.param_tipo(y),
            Expr::Interno(k, v) => {
                let nom = |i: usize| match v.get(i).map(|x| &**x) {
                    Some(Expr::Const(Valor::Txt(n))) => Ok(n.clone()),
                    _ => Err("parámetro de tipo extraño".to_string()),
                };
                let p = |marca, cota| -> R<ParamTipo> { Ok(ParamTipo { nombre: nom(0)?, marca, cota, defecto: None }) };
                match *k {
                    "TYPEVAR" => p("", None),
                    "PARAMSPEC" => p("**", None),
                    "TYPEVARTUPLE" => p("*", None),
                    "TYPEVAR_COTA" | "TYPEVAR_OPCIONES" => p("", Some(self.diferida(&v[1])?)),
                    "TIPO_DEFECTO" => Ok(ParamTipo { defecto: Some(self.diferida(&v[1])?), ..self.param_tipo(&v[0])? }),
                    _ => Err("parámetro de tipo extraño".into()),
                }
            }
            _ => Err("parámetro de tipo extraño".into()),
        }
    }

    fn params_tipo(&self, x: &E) -> R<Vec<ParamTipo>> {
        match &**x {
            Expr::Tupla(v) => v.iter().map(|y| self.param_tipo(y)).collect(),
            Expr::Const(Valor::Nada) => Ok(vec![]),
            _ => Err("parámetros de tipo extraños".into()),
        }
    }

    /// Resuelve la llamada a `<generic parameters of …>`.
    fn generica(&self, f: &Func, args: &[Arg]) -> R<Sent> {
        let v = self.sentencias_de(f.codigo)?;
        let Some(St { s: Sent::Return(Some(x)), .. }) = v.last() else { return Err("función genérica extraña".into()) };
        let previas = &v[..v.len() - 1];
        match &**x {
            Expr::Interno("FUNCION_GENERICA", p) => {
                let Expr::Funcion(g) = &*p[0] else { return Err("función genérica extraña".into()) };
                let mut g = (**g).clone();
                g.tipos = self.params_tipo(&p[1])?;
                let mut it = args.iter();
                let mut sig = || match it.next() {
                    Some(Arg::Pos(x)) => Ok(x.clone()),
                    _ => Err("función genérica sin valores por defecto".to_string()),
                };
                if matches!(&g.defs[..], [d] if matches!(&**d, Expr::Nombre(n) if n.starts_with('.'))) {
                    g.defs = match &*sig()? {
                        Expr::Tupla(l) => l.clone(),
                        Expr::Const(Valor::Tupla(l)) => l.v.iter().cloned().map(constante).collect(),
                        _ => return Err("valores por defecto extraños".into()),
                    };
                }
                if matches!(&g.defs_clave[..], [(n, _)] if n.starts_with('.')) {
                    let Expr::Dicc(l) = &*sig()? else { return Err("valores por defecto extraños".into()) };
                    g.defs_clave = l.iter().filter_map(|(k, v)| if let Some(Expr::Const(Valor::Txt(k))) = k.as_deref() { Some((k.clone(), v.clone())) } else { None }).collect();
                }
                let n = self.cod(g.codigo).nombre.clone();
                Ok(Sent::Define(vec![], e(Expr::Funcion(Box::new(g))), n))
            }
            Expr::Clase(k, n, a, _) => {
                let mut tipos = vec![];
                for s in previas {
                    if let Sent::Asigna(t, x) = &s.s {
                        if matches!(&*t[0], Expr::Nombre(n) if &**n == ".type_params") {
                            tipos = self.params_tipo(x)?;
                        }
                    }
                }
                let a = a.iter().filter(|a| !matches!(a, Arg::Pos(x) if matches!(&**x, Expr::Nombre(n) if &**n == ".generic_base") || matches!(&**x, Expr::Interno("GENERICA", _)))).cloned().collect();
                Ok(Sent::Define(vec![], e(Expr::Clase(*k, n.clone(), a, tipos)), n.clone()))
            }
            Expr::Interno("TYPEALIAS", _) => self.alias(x),
            _ => Err("función genérica extraña".into()),
        }
    }

    fn alias(&self, x: &E) -> R<Sent> {
        if let Expr::Interno("TYPEALIAS", p) = &**x {
            if let Expr::Tupla(v) = &*p[0] {
                if let [n, t, f] = &v[..] {
                    if let Expr::Const(Valor::Txt(n)) = &**n {
                        return Ok(Sent::AliasTipo(n.clone(), self.params_tipo(t)?, self.diferida(f)?));
                    }
                }
            }
        }
        Err("alias de tipo extraño".into())
    }

    fn bloque_clase(&mut self, k: usize, n: &N) {
        let cl = self.clase.replace(n.clone());
        self.ambitos.push(self.codigo);
        self.sangria += 1;
        self.cuerpo_o_fallo(k, "clase");
        self.sangria -= 1;
        self.ambitos.pop();
        self.clase = cl;
    }

    fn tipos(&mut self, v: &[ParamTipo]) -> R<String> {
        if v.is_empty() {
            return Ok(String::new());
        }
        let mut r = vec![];
        for p in v {
            let mut s = format!("{}{}", p.marca, self.n(&p.nombre)?);
            if let Some(c) = &p.cota {
                let _ = write!(s, ": {}", self.x(c, P_PRUEBA)?);
            }
            if let Some(c) = &p.defecto {
                let _ = write!(s, " = {}", if let Expr::Estrella(y) = &**c { format!("*{}", self.x(y, P_BOR)?) } else { self.x(c, P_PRUEBA)? });
            }
            r.push(s);
        }
        Ok(format!("[{}]", r.join(", ")))
    }

    // ------------------------------------------------------------------
    // Funciones

    fn anotacion(&mut self, a: &E) -> R<String> {
        // Con `from __future__ import annotations` se guardan como texto.
        let fut = if self.m.ver == 8 { 0x1100000 } else { 0x1000000 };
        if self.cod(self.codigo).flags & fut != 0 || self.cod(self.m.raiz).flags & fut != 0 {
            if let Expr::Const(Valor::Txt(t)) = &**a {
                if !t.contains('\n') {
                    return Ok(t.to_string());
                }
            }
        }
        match &**a {
            Expr::Estrella(x) => Ok(format!("*{}", self.x(x, P_BOR)?)),
            _ => self.x(a, P_PRUEBA),
        }
    }

    fn parametros(&mut self, f: &Func, tipos: bool) -> R<(String, String)> {
        let c = self.cod(f.codigo);
        let pares: Vec<(N, E)> = match &f.anot {
            None => vec![],
            Some(Anot::Pares(p)) => p.clone(),
            Some(Anot::Diferida(k)) => self.anotaciones_diferidas(*k)?.into_iter().map(|x| (x.2, x.3)).collect(),
        };
        let busca = |n: &str| pares.iter().find(|p| &*p.0 == n).map(|p| p.1.clone());
        let mut v: Vec<String> = vec![];
        let (na, nk) = (c.args as usize, c.solo_clave as usize);
        let nd = f.defs.len();
        if nd > na {
            return Err("más valores por defecto que parámetros".into());
        }
        let mut usadas = 0;
        let mut uno = |s: &mut Self, i: usize, pre: &str, d: Option<&E>| -> R<String> {
            let n = &c.locales[i];
            let mut t = format!("{pre}{}", s.n(n)?);
            let a = busca(n);
            if let (Some(a), true) = (&a, tipos) {
                usadas += 1;
                let _ = write!(t, ": {}", s.anotacion(a)?);
            }
            if let Some(d) = d {
                let d = s.x(d, P_PRUEBA)?;
                let _ = if a.is_some() { write!(t, " = {d}") } else { write!(t, "={d}") };
            }
            Ok(t)
        };
        for i in 0..na {
            let d = (i + nd).checked_sub(na).map(|j| &f.defs[j]);
            v.push(uno(self, i, "", d)?);
            if c.solo_pos as usize == i + 1 {
                v.push("/".into());
            }
        }
        let mut j = na + nk;
        if c.flags & 4 != 0 {
            v.push(uno(self, j, "*", None)?);
            j += 1;
        } else if nk > 0 {
            v.push("*".into());
        }
        for i in na..na + nk {
            let d = f.defs_clave.iter().find(|p| p.0 == c.locales[i]).map(|p| p.1.clone());
            v.push(uno(self, i, "", d.as_ref())?);
        }
        if c.flags & 8 != 0 {
            v.push(uno(self, j, "**", None)?);
        }
        let ret = match busca("return") {
            Some(r) if tipos => {
                usadas += 1;
                format!(" -> {}", self.anotacion(&r)?)
            }
            _ => String::new(),
        };
        if usadas != pares.len() {
            return Err("anotaciones de parámetros inexistentes".into());
        }
        Ok((v.join(", "), ret))
    }

    fn funcion(&mut self, decos: &[E], f: &Func, nombre: &N) -> R<()> {
        for d in decos {
            let t = self.x(d, P_PRUEBA)?;
            self.linea(&format!("@{t}"));
        }
        let c = self.cod(f.codigo);
        let (p, r) = self.parametros(f, true)?;
        let t = self.tipos(&f.tipos)?;
        let asinc = if c.flags & 0x280 != 0 { "async " } else { "" };
        let n = self.n(nombre)?;
        self.linea(&format!("{asinc}def {n}{t}({p}){r}:"));
        self.ambitos.push(self.codigo);
        self.sangria += 1;
        self.cuerpo_o_fallo(f.codigo, "función");
        self.sangria -= 1;
        self.ambitos.pop();
        Ok(())
    }

    fn define(&mut self, decos: &[E], d: &E, n: &N) -> R<()> {
        match &**d {
            Expr::Funcion(f) => self.funcion(decos, f, n),
            Expr::Clase(k, cn, bases, tipos) => {
                for d in decos {
                    let t = self.x(d, P_PRUEBA)?;
                    self.linea(&format!("@{t}"));
                }
                let a = self.args(bases)?;
                let t = self.tipos(tipos)?;
                let n = self.n(n)?;
                self.linea(&format!("class {n}{t}{}:", if bases.is_empty() { String::new() } else { format!("({a})") }));
                self.bloque_clase(*k, cn);
                Ok(())
            }
            Expr::Llamada(g, a) => {
                let Expr::Funcion(g) = &**g else { return Err("definición extraña".into()) };
                match self.generica(g, a)? {
                    Sent::Define(_, d, _) => {
                        // El ámbito genérico cuenta como función contenedora.
                        self.ambitos.push(g.codigo);
                        let r = self.define(decos, &d, n);
                        self.ambitos.pop();
                        r
                    }
                    s => self.sent(&st(0, s)),
                }
            }
            _ => Err("definición extraña".into()),
        }
    }

    // ------------------------------------------------------------------
    // Sentencias

    fn bloque(&mut self, v: &[St]) -> R<()> {
        self.hondo += 1;
        if self.hondo > HONDO {
            return Err("anidamiento excesivo".into());
        }
        self.sangria += 1;
        let ini = self.out.len();
        self.lista(v)?;
        if self.out.len() == ini {
            self.linea("pass");
        }
        self.sangria -= 1;
        self.hondo -= 1;
        Ok(())
    }

    fn lista(&mut self, v: &[St]) -> R<()> {
        for s in v {
            self.sent(s)?;
        }
        Ok(())
    }

    fn sent(&mut self, s: &St) -> R<()> {
        let ini = self.out.len();
        match &s.s {
            Sent::Expr(x) => {
                let t = self.x(x, P_NADA)?;
                self.linea(&t);
            }
            Sent::Asigna(ts, x) => {
                if matches!(&**x, Expr::Interno("TYPEALIAS", _)) && ts.len() == 1 {
                    let a = self.alias(x)?;
                    return self.sent(&st(s.l, a));
                }
                let mut t = String::new();
                for d in ts {
                    t.push_str(&self.destino(d)?);
                    t.push_str(" = ");
                }
                t.push_str(&self.derecha(x)?);
                self.linea(&t);
            }
            Sent::AsignaOp(o, a, b) => {
                let t = format!("{} {}= {}", self.x(a, P_PRIM)?, o.signo(), self.derecha(b)?);
                self.linea(&t);
            }
            Sent::Anota(a, b, x) => {
                let mut t = format!("{}: {}", self.x(a, P_PRIM)?, self.anotacion(b)?);
                if let Some(x) = x {
                    let _ = write!(t, " = {}", self.derecha(x)?);
                }
                self.linea(&t);
            }
            Sent::Borra(v) => {
                let t = v.iter().map(|x| self.x(x, P_PRIM)).collect::<R<Vec<_>>>()?.join(", ");
                self.linea(&format!("del {t}"));
            }
            Sent::Return(x) => {
                let t = match x {
                    Some(x) if matches!(&**x, Expr::Yield(_) | Expr::YieldDe(_)) => format!("return ({})", self.x(x, P_NADA)?),
                    Some(x) if **x != Expr::Const(Valor::Nada) => format!("return {}", self.derecha(x)?),
                    _ => "return".into(),
                };
                self.linea(&t);
            }
            Sent::Raise(Some(x), None) if es_asercion(x) => {
                // `assert False, …`: el compilador elimina la prueba constante.
                let mut t = "assert False".to_string();
                if let Expr::Llamada(_, a) = &**x {
                    let _ = write!(t, ", {}", self.args(a)?);
                }
                self.linea(&t);
            }
            Sent::Raise(a, b) => {
                let mut t = "raise".to_string();
                if let Some(a) = a {
                    let _ = write!(t, " {}", self.x(a, P_PRUEBA)?);
                }
                if let Some(b) = b {
                    let _ = write!(t, " from {}", self.x(b, P_PRUEBA)?);
                }
                self.linea(&t);
            }
            Sent::Assert(a, b) => {
                let mut t = format!("assert {}", self.x(a, P_PRUEBA)?);
                if let Some(b) = b {
                    let _ = write!(t, ", {}", self.x(b, P_PRUEBA)?);
                }
                self.linea(&t);
            }
            Sent::Importa(n, a) => {
                let mut t = format!("import {n}");
                if !n.split('.').all(identificador) {
                    return Err("nombre de módulo no representable".into());
                }
                if let Some(a) = a {
                    let _ = write!(t, " as {}", self.n(a)?);
                }
                self.linea(&t);
            }
            Sent::ImportaDe(k, m, l) => {
                if *k > 1000 || !(m.is_empty() && *k > 0 || m.split('.').all(identificador)) {
                    return Err("nombre de módulo no representable".into());
                }
                let mut v = vec![];
                for (n, a) in l {
                    let mut t = self.n(n)?;
                    if let Some(a) = a {
                        let _ = write!(t, " as {}", self.n(a)?);
                    }
                    v.push(t);
                }
                self.linea(&format!("from {}{m} import {}", ".".repeat(*k as usize), v.join(", ")));
            }
            Sent::ImportaTodo(k, m) => {
                if *k > 1000 {
                    return Err("nivel de importación desmesurado".into());
                }
                self.linea(&format!("from {}{m} import *", ".".repeat(*k as usize)));
            }
            Sent::Break => self.linea("break"),
            Sent::Continue => self.linea("continue"),
            Sent::Si(..) => {
                let mut s = &s.s;
                let mut pal = "if";
                while let Sent::Si(c, a, b) = s {
                    let t = self.x(c, P_NADA)?;
                    self.linea(&format!("{pal} {t}:"));
                    self.bloque(a)?;
                    match &b[..] {
                        [] => break,
                        [St { s: x @ Sent::Si(..), .. }] => {
                            s = x;
                            pal = "elif";
                        }
                        _ => {
                            self.linea("else:");
                            self.bloque(b)?;
                            break;
                        }
                    }
                }
            }
            Sent::Mientras(c, a, b) => {
                let t = self.x(c, P_NADA)?;
                self.linea(&format!("while {t}:"));
                self.bloque(sin_continue(a))?;
                self.sino(b)?;
            }
            Sent::Para(asinc, d, it, a, b) => {
                let t = format!("{}for {} in {}:", if *asinc { "async " } else { "" }, self.destino(d)?, self.derecha(it)?);
                self.linea(&t);
                self.bloque(sin_continue(a))?;
                self.sino(b)?;
            }
            Sent::Intenta { cuerpo, manejadores, grupo, sino, fin } => {
                self.linea("try:");
                match &cuerpo[..] {
                    // try/except/finally se compila como dos bloques anidados.
                    [St { s: Sent::Intenta { cuerpo: c2, manejadores: m2, grupo: g2, sino: s2, fin: f2 }, .. }] if manejadores.is_empty() && f2.is_empty() && !m2.is_empty() => {
                        self.bloque(c2)?;
                        self.manejadores(m2, *g2)?;
                        self.sino(s2)?;
                    }
                    _ => {
                        self.bloque(cuerpo)?;
                        self.manejadores(manejadores, *grupo)?;
                        self.sino(sino)?;
                    }
                }
                if manejadores.is_empty() {
                    self.linea("finally:");
                    self.bloque(fin)?;
                }
            }
            Sent::Con(asinc, items, cuerpo) => {
                let mut items = items.clone();
                let mut cuerpo = cuerpo;
                // `with a, b:` equivale a dos bloques anidados en la misma línea.
                while let [St { l, s: Sent::Con(a2, i2, c2) }] = &cuerpo[..] {
                    if a2 != asinc || *l != s.l || *l == 0 {
                        break;
                    }
                    items.extend(i2.iter().cloned());
                    cuerpo = c2;
                }
                let mut v = vec![];
                for (x, d) in &items {
                    let mut t = self.x(x, P_PRUEBA)?;
                    if let Some(d) = d {
                        let _ = write!(t, " as {}", if matches!(&**d, Expr::Tupla(_)) { format!("({})", self.destino(d)?) } else { self.destino(d)? });
                    }
                    v.push(t);
                }
                self.linea(&format!("{}with {}:", if *asinc { "async " } else { "" }, v.join(", ")));
                self.bloque(cuerpo)?;
            }
            Sent::Match(x, casos) => {
                let t = self.derecha(x)?;
                self.linea(&format!("match {t}:"));
                self.sangria += 1;
                for c in casos {
                    let mut t = format!("case {}", self.patron(&c.patron, 0)?);
                    if let Some(g) = &c.guarda {
                        let _ = write!(t, " if {}", self.x(g, P_NADA)?);
                    }
                    self.linea(&format!("{t}:"));
                    self.bloque(&c.cuerpo)?;
                }
                self.sangria -= 1;
            }
            Sent::Define(d, x, n) => {
                self.define(d, x, n)?;
            }
            Sent::AliasTipo(n, p, x) => {
                let t = format!("type {}{} = {}", self.n(n)?, self.tipos(p)?, self.x(x, P_PRUEBA)?);
                self.linea(&t);
            }
            Sent::DestinoFor(_) | Sent::DestinoWith(_) | Sent::NombreExc(_) | Sent::Agrega(..) => return Err("marca interna sin consumir".into()),
        }
        // Solo cuenta lo nuevo de esta sentencia simple; los bloques ya se contaron.
        if self.out.len() > LIMITE {
            return Err("salida desmesurada".into());
        }
        let _ = ini;
        Ok(())
    }

    fn sino(&mut self, v: &[St]) -> R<()> {
        if !v.is_empty() {
            self.linea("else:");
            self.bloque(v)?;
        }
        Ok(())
    }

    fn manejadores(&mut self, v: &[Manejador], grupo: bool) -> R<()> {
        for m in v {
            let mut t = if grupo { "except*".to_string() } else { "except".to_string() };
            if let Some(x) = &m.tipo {
                let _ = write!(t, " {}", self.x(x, P_PRUEBA)?);
            }
            if let Some(n) = &m.nombre {
                let _ = write!(t, " as {}", self.x(n, P_PRIM)?);
            }
            self.linea(&format!("{t}:"));
            self.bloque(&m.cuerpo)?;
        }
        Ok(())
    }

    // ------------------------------------------------------------------
    // Patrones

    fn patron(&mut self, p: &Patron, prec: u8) -> R<String> {
        self.hondo += 1;
        if self.hondo > HONDO {
            return Err("anidamiento excesivo".into());
        }
        let r = match p {
            Patron::Todo => "_".into(),
            Patron::Captura(n) => self.n(n)?,
            Patron::Valor(x) => self.x(x, P_SUMA)?,
            Patron::Resto(n) => format!("*{}", n.as_ref().map_or(Ok("_".to_string()), |n| self.n(n))?),
            Patron::Sec(v) => {
                let v = v.iter().map(|x| self.patron(x, 1)).collect::<R<Vec<_>>>()?;
                format!("[{}]", v.join(", "))
            }
            Patron::Mapa(v, r) => {
                let mut l = vec![];
                for (k, p) in v {
                    l.push(format!("{}: {}", self.x(k, P_SUMA)?, self.patron(p, 1)?));
                }
                if let Some(r) = r {
                    l.push(format!("**{}", self.n(r)?));
                }
                format!("{{{}}}", l.join(", "))
            }
            Patron::Clase(c, a, k) => {
                let mut l = a.iter().map(|x| self.patron(x, 1)).collect::<R<Vec<_>>>()?;
                for (n, p) in k {
                    l.push(format!("{}={}", self.n(n)?, self.patron(p, 1)?));
                }
                format!("{}({})", self.x(c, P_PRIM)?, l.join(", "))
            }
            Patron::O(v) => {
                let t = v.iter().map(|x| self.patron(x, 3)).collect::<R<Vec<_>>>()?.join(" | ");
                if prec > 2 { format!("({t})") } else { t }
            }
            Patron::Como(q, n) => {
                let t = format!("{} as {}", self.patron(q, 2)?, self.n(n)?);
                if prec > 1 { format!("({t})") } else { t }
            }
        };
        self.hondo -= 1;
        Ok(r)
    }

    // ------------------------------------------------------------------
    // Expresiones

    /// Lado derecho de una asignación o return: tuplas y yield sin paréntesis.
    fn derecha(&mut self, x: &E) -> R<String> {
        match &**x {
            Expr::Tupla(v) if v.len() > 1 && !v.iter().any(|y| matches!(&**y, Expr::Estrella(_))) => {
                Ok(v.iter().map(|y| self.x(y, P_PRUEBA)).collect::<R<Vec<_>>>()?.join(", "))
            }
            Expr::Yield(_) | Expr::YieldDe(_) => self.x(x, P_NADA),
            _ => self.x(x, P_PRUEBA),
        }
    }

    fn destino(&mut self, x: &E) -> R<String> {
        match &**x {
            Expr::Tupla(v) if !v.is_empty() => {
                let mut l = v.iter().map(|y| self.elem_destino(y)).collect::<R<Vec<_>>>()?;
                if l.len() == 1 {
                    l[0].push(',');
                }
                Ok(l.join(", "))
            }
            _ => self.elem_destino(x),
        }
    }
    fn elem_destino(&mut self, x: &E) -> R<String> {
        match &**x {
            Expr::Tupla(v) if v.is_empty() => Ok("()".into()),
            Expr::Tupla(_) => Ok(format!("({})", self.destino(x)?)),
            Expr::Estrella(y) => Ok(format!("*{}", self.elem_destino(y)?)),
            Expr::Nombre(_) | Expr::Attr(..) | Expr::Sub(..) => self.x(x, P_PRIM),
            _ => Err("destino de asignación extraño".into()),
        }
    }

    fn args(&mut self, v: &[Arg]) -> R<String> {
        if let [Arg::Pos(x)] = v {
            if let Some(c) = self.como_comp(x)? {
                if matches!(c, Expr::Comp(TipoComp::Gen, ..)) {
                    let t = self.expr(&c, P_NADA)?;
                    return Ok(t[1..t.len() - 1].to_string());
                }
            }
        }
        let mut l = vec![];
        for a in v {
            l.push(match a {
                Arg::Pos(x) => self.x(x, P_PRUEBA)?,
                Arg::Estrella(x) => format!("*{}", self.x(x, P_PRUEBA)?),
                Arg::Clave(n, x) => {
                    if !identificador(n) {
                        return Err("nombre de argumento no representable".into());
                    }
                    format!("{n}={}", self.x(x, P_PRUEBA)?)
                }
                Arg::Doble(x) => format!("**{}", self.x(x, P_PRUEBA)?),
            });
        }
        Ok(l.join(", "))
    }

    /// Una comprensión compilada como función aparte (≤3.11, y generadores en todas).
    fn como_comp(&mut self, x: &E) -> R<Option<Expr>> {
        let y = match &**x {
            Expr::Await(y) => y,
            _ => x,
        };
        let Expr::Llamada(f, a) = &**y else { return Ok(None) };
        let (Expr::Funcion(f), [Arg::Pos(it)]) = (&**f, &a[..]) else { return Ok(None) };
        let c = self.cod(f.codigo);
        let tipo = match &*c.nombre {
            "<listcomp>" => TipoComp::Lista,
            "<setcomp>" => TipoComp::Conjunto,
            "<dictcomp>" => TipoComp::Dicc,
            "<genexpr>" => TipoComp::Gen,
            _ => return Ok(None),
        };
        let espera = matches!(&**x, Expr::Await(_));
        if espera != (tipo != TipoComp::Gen && c.flags & 0x80 != 0) {
            return Ok(None);
        }
        let v = self.sentencias_de(f.codigo)?;
        let v = match v.last().map(|s| &s.s) {
            Some(Sent::Return(_)) => &v[..v.len() - 1],
            _ => &v[..],
        };
        let mut r = comprension(tipo, v)?;
        if let Expr::Comp(_, _, _, l) = &mut r {
            if !matches!(&*l[0].iter, Expr::Nombre(n) if &**n == ".0") {
                return Err("comprensión sin argumento".into());
            }
            l[0].iter = it.clone();
        }
        Ok(Some(r))
    }

    fn x(&mut self, x: &E, p: u8) -> R<String> {
        if let Some(c) = self.como_comp(x)? {
            return self.expr(&c, p);
        }
        self.expr(x, p)
    }

    fn lista_x(&mut self, v: &[E]) -> R<Vec<String>> {
        v.iter()
            .map(|y| match &**y {
                Expr::Estrella(z) => Ok(format!("*{}", self.x(z, P_BOR)?)),
                _ => self.x(y, P_PRUEBA),
            })
            .collect()
    }

    fn expr(&mut self, x: &Expr, p: u8) -> R<String> {
        self.hondo += 1;
        if self.hondo > HONDO {
            return Err("expresión demasiado anidada".into());
        }
        let (t, q) = self.expr_(x)?;
        self.hondo -= 1;
        self.gasta(t.len() / 8)?;
        Ok(if q < p { format!("({t})") } else { t })
    }

    fn expr_(&mut self, x: &Expr) -> R<(String, u8)> {
        Ok(match x {
            Expr::Const(c) => self.constante(c)?,
            Expr::Nombre(n) => (self.n(n)?, P_PRIM),
            Expr::Attr(a, n) => {
                let mut t = self.x(a, P_PRIM)?;
                if t.bytes().all(|b| b.is_ascii_digit()) {
                    t = format!("({t})");
                }
                (format!("{t}.{}", self.n(n)?), P_PRIM)
            }
            Expr::Sub(a, i) => {
                let t = self.x(a, P_PRIM)?;
                let i = match &**i {
                    Expr::Tupla(v) if !v.is_empty() && !v.iter().any(|y| matches!(&**y, Expr::Estrella(_))) => {
                        let mut l = self.lista_x(v)?;
                        if l.len() == 1 {
                            l[0].push(',');
                        }
                        l.join(", ")
                    }
                    Expr::Const(Valor::Tupla(v)) if !v.v.is_empty() => {
                        if v.peso > 1_000_000 {
                            return Err("constante desmesurada".into());
                        }
                        let mut l = v.v.iter().map(|y| Ok(self.constante(y)?.0)).collect::<R<Vec<_>>>()?;
                        if l.len() == 1 {
                            l[0].push(',');
                        }
                        l.join(", ")
                    }
                    _ => self.x(i, P_PRUEBA)?,
                };
                (format!("{t}[{i}]"), P_PRIM)
            }
            Expr::Llamada(f, a) => {
                let t = self.x(f, P_PRIM)?;
                (format!("{t}({})", self.args(a)?), P_PRIM)
            }
            Expr::Bin(o, a, b, sitio) => {
                if *sitio {
                    return Err("operación en sitio dentro de una expresión".into());
                }
                let q = match o {
                    OpBin::O => P_BOR,
                    OpBin::Xor => P_XOR,
                    OpBin::Y => P_BAND,
                    OpBin::Izq | OpBin::Der => P_DESP,
                    OpBin::Mas | OpBin::Menos => P_SUMA,
                    OpBin::Pot => P_POT,
                    _ => P_PROD,
                };
                if *o == OpBin::Pot {
                    (format!("{} ** {}", self.x(a, P_AWAIT)?, self.x(b, P_UN)?), q)
                } else {
                    (format!("{} {} {}", self.x(a, q)?, o.signo(), self.x(b, q + 1)?), q)
                }
            }
            Expr::Un(o, a) => match o {
                OpUn::No => match &**a {
                    // El compilador produce lo mismo con ambas formas (en 3.14, solo frente a None).
                    Expr::Cmp(b, l) if l.len() == 1 && (self.m.ver < 14 || *l[0].1 == Expr::Const(Valor::Nada)) && matches!(l[0].0, OpCmp::Es | OpCmp::NoEs | OpCmp::En | OpCmp::NoEn) => {
                        let o = match l[0].0 {
                            OpCmp::Es => OpCmp::NoEs,
                            OpCmp::NoEs => OpCmp::Es,
                            OpCmp::En => OpCmp::NoEn,
                            _ => OpCmp::En,
                        };
                        return self.expr_(&Expr::Cmp(b.clone(), vec![(o, l[0].1.clone())]));
                    }
                    _ => (format!("not {}", self.x(a, P_NO)?), P_NO),
                },
                _ => (format!("{}{}", ["-", "+", "~"][*o as usize], self.x(a, P_UN)?), P_UN),
            },
            Expr::Cmp(a, l) => {
                let mut t = self.x(a, P_BOR)?;
                for (o, b) in l {
                    let b = match &**b {
                        // Solo en este contexto una tupla constante pudo ser un conjunto o lista literal.
                        Expr::Const(Valor::Congelado(v)) if matches!(o, OpCmp::En | OpCmp::NoEn) => self.conjunto(v)?,
                        _ => self.x(b, P_BOR)?,
                    };
                    let _ = write!(t, " {} {b}", o.signo());
                }
                (t, P_CMP)
            }
            Expr::Bool(y, v) => {
                let q = if *y { P_Y } else { P_O };
                let mut l = vec![];
                for z in v {
                    match &**z {
                        Expr::Bool(k, w) if k == y => {
                            for z in w {
                                l.push(self.x(z, q + 1)?);
                            }
                        }
                        _ => l.push(self.x(z, q + 1)?),
                    }
                }
                (l.join(if *y { " and " } else { " or " }), q)
            }
            Expr::Si(c, a, b) => (format!("{} if {} else {}", self.x(a, P_O)?, self.x(c, P_O)?, self.x(b, P_PRUEBA)?), P_PRUEBA),
            Expr::Tupla(v) => {
                let mut l = self.lista_x(v)?;
                if l.len() == 1 {
                    l[0].push(',');
                }
                (format!("({})", l.join(", ")), P_PRIM)
            }
            Expr::Lista(v) => (format!("[{}]", self.lista_x(v)?.join(", ")), P_PRIM),
            Expr::Conj(v) if v.is_empty() => ("{*()}".into(), P_PRIM),
            Expr::Conj(v) => (format!("{{{}}}", self.lista_x(v)?.join(", ")), P_PRIM),
            Expr::Dicc(v) => {
                let mut l = vec![];
                for (k, y) in v {
                    l.push(match k {
                        Some(k) => format!("{}: {}", self.x(k, P_PRUEBA)?, self.x(y, P_PRUEBA)?),
                        None => format!("**{}", self.x(y, P_BOR)?),
                    });
                }
                (format!("{{{}}}", l.join(", ")), P_PRIM)
            }
            Expr::Estrella(y) => (format!("*{}", self.x(y, P_BOR)?), P_NADA),
            Expr::Rebanada(a, b, c) => {
                let mut t = String::new();
                if let Some(a) = a {
                    t.push_str(&self.x(a, P_PRUEBA)?);
                }
                t.push(':');
                if let Some(b) = b {
                    t.push_str(&self.x(b, P_PRUEBA)?);
                }
                if let Some(c) = c {
                    t.push(':');
                    t.push_str(&self.x(c, P_PRUEBA)?);
                }
                (t, P_PRIM)
            }
            Expr::Formato(a, c, f) => (self.ftexto("f", &[Trozo::Valor(a.clone(), *c, f.clone(), None)])?, P_PRIM),
            Expr::FTexto(v) => (self.ftexto("f", v)?, P_PRIM),
            Expr::TTexto(v) => (self.ftexto("t", v)?, P_PRIM),
            Expr::Funcion(f) => self.lambda(f)?,
            Expr::Comp(t, a, b, l) => {
                let mut s = self.x(a, P_PRUEBA)?;
                if let Some(b) = b {
                    // En los diccionarios la clave se evalúa antes que el valor.
                    let _ = write!(s, ": {}", self.x(b, P_PRUEBA)?);
                }
                for k in l {
                    let _ = write!(s, "{} for {} in {}", if k.asinc { " async" } else { "" }, self.destino(&k.destino)?, self.x(&k.iter, P_O)?);
                    for c in &k.cond {
                        let _ = write!(s, " if {}", self.x(c, P_O)?);
                    }
                }
                let (i, f) = match t {
                    TipoComp::Lista => ('[', ']'),
                    TipoComp::Gen => ('(', ')'),
                    _ => ('{', '}'),
                };
                (format!("{i}{s}{f}"), P_PRIM)
            }
            Expr::Yield(a) => match a {
                Some(a) if **a != Expr::Const(Valor::Nada) => (format!("yield {}", self.derecha(a)?), P_NADA),
                _ => ("yield".into(), P_NADA),
            },
            Expr::YieldDe(a) => (format!("yield from {}", self.x(a, P_PRUEBA)?), P_NADA),
            Expr::Await(a) => (format!("await {}", self.x(a, P_PRIM)?), P_AWAIT),
            Expr::Asigna(t, a) => {
                let mut s = self.x(a, P_PRUEBA)?;
                for (i, d) in t.iter().enumerate() {
                    let Expr::Nombre(n) = &**d else { return Err("asignación encadenada como expresión".into()) };
                    s = if i + 1 == t.len() { format!("({} := {s})", self.n(n)?) } else { format!("({} := {s})", self.n(n)?) };
                }
                (s, P_PRIM)
            }
            Expr::ErrorAsercion if self.m.ver == 8 => ("AssertionError".into(), P_PRIM),
            Expr::ErrorAsercion => return Err("AssertionError fuera de un assert".into()),
            Expr::Interno(k, _) => return Err(format!("valor interno sin resolver ({k})")),
            Expr::Interpol(..) | Expr::Clase(..) | Expr::ConstruyeClase | Expr::Marca(_) => return Err("valor interno sin resolver".into()),
        })
    }

    fn lambda(&mut self, f: &Func) -> R<(String, u8)> {
        let c = self.cod(f.codigo);
        if &*c.nombre != "<lambda>" {
            return Err(format!("función «{}» usada como valor", c.nombre));
        }
        let v = self.sentencias_de(f.codigo)?;
        let cuerpo = como_expresion(v)?;
        let (p, _) = self.parametros(f, false)?;
        let co = std::mem::replace(&mut self.codigo, f.codigo);
        self.ambitos.push(co);
        let t = self.x(&cuerpo, P_PRUEBA)?;
        self.ambitos.pop();
        self.codigo = co;
        self.recuperadas += 1;
        Ok((if p.is_empty() { format!("lambda: {t}") } else { format!("lambda {p}: {t}") }, P_PRUEBA))
    }

    fn conjunto(&mut self, v: &crate::marshal::Compuesto) -> R<String> {
        if v.v.is_empty() || v.peso > 1_000_000 {
            return Err("conjunto constante no representable".into());
        }
        let l = v.v.iter().map(|y| Ok(self.constante(y)?.0)).collect::<R<Vec<_>>>()?;
        Ok(format!("{{{}}}", l.join(", ")))
    }

    fn constante(&mut self, c: &Valor) -> R<(String, u8)> {
        let real = |b: u64| {
            let f = f64::from_bits(b);
            if f.is_nan() {
                "(1e999 - 1e999)".to_string()
            } else if f.is_infinite() {
                if f > 0.0 { "1e999".into() } else { "-1e999".into() }
            } else {
                format!("{f:?}")
            }
        };
        self.gasta(c.peso().min(1 << 40) as usize)?;
        Ok(match c {
            Valor::Nulo => return Err("constante nula".into()),
            Valor::Nada => ("None".into(), P_PRIM),
            Valor::Si => ("True".into(), P_PRIM),
            Valor::No => ("False".into(), P_PRIM),
            Valor::Elipsis => ("...".into(), P_PRIM),
            Valor::Ent(i) => (i.to_string(), if *i < 0 { P_UN } else { P_PRIM }),
            Valor::EntGrande(s, h) => (format!("{}0x{h}", if *s { "-" } else { "" }), if *s { P_UN } else { P_PRIM }),
            Valor::Real(b) => {
                let t = real(*b);
                let q = if t.starts_with('-') { P_UN } else { P_PRIM };
                (t, q)
            }
            Valor::Complejo(r, i) => {
                let im = real(*i & !(1 << 63));
                let neg = *i >> 63 != 0;
                match (*r, neg) {
                    (0, false) => (format!("{im}j"), P_PRIM),
                    (0x8000_0000_0000_0000, true) => (format!("-{im}j"), P_UN),
                    _ => (format!("({} {} {im}j)", real(*r), if neg { "-" } else { "+" }), P_PRIM),
                }
            }
            Valor::Txt(_) | Valor::TxtRaro(_) | Valor::Bytes(_) => {
                let q = if self.veta.contains(&'\'') && !self.veta.contains(&'"') { '"' } else { '\'' };
                (cadena(c, q, self.veta.is_empty()), P_PRIM)
            }
            Valor::Tupla(v) => {
                let mut l = v.v.iter().map(|y| Ok(self.constante(y)?.0)).collect::<R<Vec<_>>>()?;
                if l.len() == 1 {
                    l[0].push(',');
                }
                (format!("({})", l.join(", ")), P_PRIM)
            }
            Valor::Congelado(v) => (self.conjunto(v)?, P_PRIM),
            Valor::Rebanada(v) => {
                let mut l = vec![];
                for (i, y) in v.v.iter().enumerate() {
                    l.push(if *y == Valor::Nada && i < 2 { String::new() } else { self.constante(y)?.0 });
                }
                if v.v.get(2) == Some(&Valor::Nada) {
                    l.pop();
                }
                (l.join(":"), P_NADA + P_PRUEBA)
            }
            Valor::Lista(_) => return Err("lista constante".into()),
            Valor::Codigo(_) => return Err("código usado como valor".into()),
        })
    }

    fn ftexto(&mut self, pre: &str, v: &[Trozo]) -> R<String> {
        let veta = self.veta.clone();
        let nuevo = self.m.ver >= 12;
        let mut ultimo = Err("texto con formato no representable".into());
        for q in ["'", "\"", "'''", "\"\"\""] {
            let c = q.chars().next().unwrap_or('\'');
            // Dentro de otra f-string no se pueden repetir comillas antes de 3.12.
            if veta.contains(&c) && !(nuevo && q == "\"\"\"") {
                continue;
            }
            self.veta = veta.clone();
            self.veta.push(c);
            let r = self.ftrozos(v, c, q, nuevo);
            self.veta = veta.clone();
            match r {
                Ok(t) => {
                    ultimo = Ok(format!("{pre}{q}{t}{q}"));
                    break;
                }
                Err(e) => ultimo = Err(e),
            }
        }
        ultimo
    }

    fn ftrozos(&mut self, v: &[Trozo], c: char, q: &str, nuevo: bool) -> R<String> {
        let mut s = String::new();
        for t in v {
            match t {
                Trozo::Texto(x) => match &**x {
                    Expr::Const(Valor::Txt(t)) => s.push_str(&escapa(t, c, false).replace('{', "{{").replace('}', "}}")),
                    Expr::Const(k @ Valor::TxtRaro(_)) => {
                        let t = cadena(k, c, false);
                        s.push_str(&t[1..t.len() - 1].replace('{', "{{").replace('}', "}}"));
                    }
                    _ => return Err("trozo de texto extraño".into()),
                },
                Trozo::Valor(x, conv, esp, texto) => {
                    let mut t = self.x(x, P_O)?;
                    if let Some(k) = texto {
                        // En las t-strings el texto original forma parte del valor.
                        t = k.to_string();
                    }
                    if !nuevo && (t.contains('\\') || t.contains(q) || t.contains('#') || q.len() == 1 && t.contains('\n')) {
                        return Err("expresión no representable dentro de una f-string".into());
                    }
                    if t.starts_with('{') {
                        t.insert(0, ' ');
                    }
                    let _ = write!(s, "{{{t}");
                    if let Some(k) = conv {
                        let _ = write!(s, "!{k}");
                    }
                    if let Some(f) = esp {
                        s.push(':');
                        match &**f {
                            Expr::Const(Valor::Txt(t)) => s.push_str(&escapa(t, c, false).replace('{', "{{").replace('}', "}}")),
                            Expr::FTexto(l) => s.push_str(&self.ftrozos(l, c, q, nuevo)?),
                            Expr::Formato(a, k, g) => s.push_str(&self.ftrozos(&[Trozo::Valor(a.clone(), *k, g.clone(), None)], c, q, nuevo)?),
                            _ => return Err("formato extraño".into()),
                        }
                    }
                    s.push('}');
                }
            }
        }
        Ok(s)
    }
}

pub fn es_comp(n: &str) -> bool {
    matches!(n, "<listcomp>" | "<setcomp>" | "<dictcomp>" | "<genexpr>")
}

fn es_asercion(x: &E) -> bool {
    match &**x {
        Expr::ErrorAsercion => true,
        Expr::Llamada(f, a) => **f == Expr::ErrorAsercion && matches!(&a[..], [Arg::Pos(_)]),
        _ => false,
    }
}

fn es_guarda_formato(v: &[St]) -> bool {
    matches!(v, [St { s: Sent::Raise(Some(x), None), .. }] if matches!(&**x, Expr::Interno("NotImplementedError", _)))
}

/// Un `continue` al final del cuerpo de un bucle sobra.
fn sin_continue(v: &[St]) -> &[St] {
    match v {
        [r @ .., St { s: Sent::Continue, .. }] => r,
        _ => v,
    }
}

/// Quita los `return None` implícitos del final de una función.
fn cola_bucle(v: &mut [St]) {
    match v.last_mut().map(|x| &mut x.s) {
        Some(Sent::Mientras(_, a, _) | Sent::Para(_, _, _, a, _)) => retorno_a_break(a),
        Some(Sent::Si(_, a, b)) => {
            cola_bucle(a);
            cola_bucle(b);
        }
        _ => {}
    }
}

fn retorno_a_break(v: &mut [St]) {
    for x in v {
        match &mut x.s {
            Sent::Return(Some(y)) if **y == Expr::Const(Valor::Nada) => x.s = Sent::Break,
            Sent::Si(_, a, b) => {
                retorno_a_break(a);
                retorno_a_break(b);
            }
            Sent::Con(_, _, a) => retorno_a_break(a),
            Sent::Intenta { cuerpo, manejadores, sino, fin, .. } => {
                retorno_a_break(cuerpo);
                manejadores.iter_mut().for_each(|m| retorno_a_break(&mut m.cuerpo));
                retorno_a_break(sino);
                retorno_a_break(fin);
            }
            Sent::Match(_, c) => c.iter_mut().for_each(|k| retorno_a_break(&mut k.cuerpo)),
            _ => {}
        }
    }
}

/// ¿Queda algún `return None` que no cabe fuera de una función?
fn hay_retorno(v: &[St]) -> bool {
    v.iter().any(|x| match &x.s {
        Sent::Return(Some(y)) => **y == Expr::Const(Valor::Nada),
        Sent::Si(_, a, b) | Sent::Mientras(_, a, b) | Sent::Para(_, _, _, a, b) => hay_retorno(a) || hay_retorno(b),
        Sent::Con(_, _, a) => hay_retorno(a),
        Sent::Intenta { cuerpo, manejadores, sino, fin, .. } => hay_retorno(cuerpo) || manejadores.iter().any(|m| hay_retorno(&m.cuerpo)) || hay_retorno(sino) || hay_retorno(fin),
        Sent::Match(_, c) => c.iter().any(|k| hay_retorno(&k.cuerpo)),
        _ => false,
    })
}

/// Quita los `return None` implícitos del final.
pub fn cola_none(v: &mut Vec<St>) {
    while matches!(v.last(), Some(St { s: Sent::Return(Some(x)), .. }) if **x == Expr::Const(Valor::Nada)) {
        v.pop();
    }
    match v.last_mut().map(|s| &mut s.s) {
        Some(Sent::Si(_, a, b)) => {
            cola_none(a);
            cola_none(b);
        }
        Some(Sent::Con(_, _, a)) => cola_none(a),
        Some(Sent::Intenta { cuerpo, manejadores, sino, .. }) => {
            if sino.is_empty() {
                cola_none(cuerpo);
            } else {
                cola_none(sino);
            }
            for m in manejadores {
                cola_none(&mut m.cuerpo);
            }
        }
        Some(Sent::Match(_, c)) => {
            for k in c {
                cola_none(&mut k.cuerpo);
            }
        }
        _ => {}
    }
}

/// ≤3.13: `__annotations__['x'] = T` procede de `x: T`.
fn anota_simple(v: &mut Vec<St>) {
    let mut i = 0;
    while i < v.len() {
        let l = v[i].l;
        let mut par = None;
        match &mut v[i].s {
            Sent::Asigna(t, a) if t.len() == 1 => {
                if let Expr::Sub(b, k) = &*t[0] {
                    if let (Expr::Nombre(n), Expr::Const(Valor::Txt(k))) = (&**b, &**k) {
                        if &**n == "__annotations__" && identificador(k) {
                            par = Some((nombre(k), a.clone()));
                        }
                    }
                }
            }
            Sent::Si(_, a, b) | Sent::Mientras(_, a, b) | Sent::Para(_, _, _, a, b) => {
                anota_simple(a);
                anota_simple(b);
            }
            Sent::Con(_, _, a) => anota_simple(a),
            Sent::Intenta { cuerpo, manejadores, sino, fin, .. } => {
                anota_simple(cuerpo);
                anota_simple(sino);
                anota_simple(fin);
                manejadores.iter_mut().for_each(|m| anota_simple(&mut m.cuerpo));
            }
            Sent::Match(_, c) => c.iter_mut().for_each(|k| anota_simple(&mut k.cuerpo)),
            _ => {}
        }
        if let Some((n, a)) = par {
            let previo = i.checked_sub(1).and_then(|j| match &v[j] {
                St { l: m, s: Sent::Asigna(t, x) } if t.len() == 1 && t[0] == n && (*m == l || *m == 0 || l == 0) => Some(x.clone()),
                _ => None,
            });
            if let Some(x) = previo {
                v.remove(i);
                i -= 1;
                v[i].s = Sent::Anota(n, a, Some(x));
            } else {
                v[i].s = Sent::Anota(n, a, None);
            }
        }
        i += 1;
    }
}

type Anotadas = [(u32, Option<i64>, N, E)];

/// 3.14: coloca las anotaciones condicionales donde se registró su índice.
fn anota_cond(v: &mut Vec<St>, an: &Anotadas, usadas: &mut [bool], h: u32) -> R<()> {
    if h > HONDO {
        return Err("anidamiento excesivo".into());
    }
    let mut i = 0;
    while i < v.len() {
        let l = v[i].l;
        let mut idx = None;
        match &mut v[i].s {
            Sent::Expr(x) => {
                if let Expr::Interno("ANOT_COND", k) = &**x {
                    let Expr::Const(Valor::Ent(k)) = &*k[0] else { return Err("anotación condicional extraña".into()) };
                    idx = Some(an.iter().position(|a| a.1 == Some(*k)).ok_or("anotación condicional sin definir")?);
                }
            }
            Sent::Si(_, a, b) | Sent::Mientras(_, a, b) | Sent::Para(_, _, _, a, b) => {
                anota_cond(a, an, usadas, h + 1)?;
                anota_cond(b, an, usadas, h + 1)?;
            }
            Sent::Con(_, _, a) => anota_cond(a, an, usadas, h + 1)?,
            Sent::Intenta { cuerpo, manejadores, sino, fin, .. } => {
                anota_cond(cuerpo, an, usadas, h + 1)?;
                anota_cond(sino, an, usadas, h + 1)?;
                anota_cond(fin, an, usadas, h + 1)?;
                for m in manejadores {
                    anota_cond(&mut m.cuerpo, an, usadas, h + 1)?;
                }
            }
            Sent::Match(_, c) => {
                for k in c {
                    anota_cond(&mut k.cuerpo, an, usadas, h + 1)?;
                }
            }
            _ => {}
        }
        if let Some(j) = idx {
            usadas[j] = true;
            let d = nombre(&an[j].2);
            let a = an[j].3.clone();
            let previo = i.checked_sub(1).and_then(|q| match &v[q].s {
                Sent::Asigna(t, x) if t.len() == 1 && t[0] == d => Some(x.clone()),
                _ => None,
            });
            if let Some(x) = previo {
                v.remove(i);
                i -= 1;
                v[i].s = Sent::Anota(d, a, Some(x));
            } else {
                v[i] = st(l, Sent::Anota(d, a, None));
            }
        }
        i += 1;
    }
    Ok(())
}

/// El cuerpo de una lambda, aunque el compilador haya duplicado su `return`.
fn como_expresion(v: &[St]) -> R<E> {
    match v {
        [St { s: Sent::Return(Some(x)), .. }, ..] => Ok(x.clone()),
        [St { s: Sent::Si(c, a, b), .. }, r @ ..] => {
            let mut b = b.clone();
            b.extend(r.iter().cloned());
            Ok(e(Expr::Si(c.clone(), como_expresion(a)?, como_expresion(&b)?)))
        }
        [St { s: Sent::Expr(x), .. }] | [St { s: Sent::Expr(x), .. }, St { s: Sent::Return(_), .. }] if matches!(&**x, Expr::Yield(_) | Expr::YieldDe(_)) => Ok(x.clone()),
        _ => Err("lambda con sentencias".into()),
    }
}

/// Escapa el contenido de una cadena delimitada por `q` ('\0' para no escapar comillas).
fn escapa(t: &str, q: char, doc: bool) -> String {
    let mut s = String::with_capacity(t.len() + 2);
    for c in t.chars() {
        escapa_c(&mut s, c, q, doc);
    }
    s
}

fn escapa_c(s: &mut String, c: char, q: char, doc: bool) {
    let _ = match c {
        '\\' => write!(s, "\\\\"),
        '\n' => write!(s, "\\n"),
        '\r' => write!(s, "\\r"),
        '\t' if !doc => write!(s, "\\t"),
        '\t' => write!(s, "\t"),
        c if c == q => write!(s, "\\{c}"),
        ' '..='~' => write!(s, "{c}"),
        c if (c as u32) < 0x100 && !(0xa1..=0xff).contains(&(c as u32)) || c as u32 == 0xad => write!(s, "\\x{:02x}", c as u32),
        c if c.is_alphanumeric() => write!(s, "{c}"),
        c if (c as u32) < 0x10000 && (c.is_control() || c.is_whitespace() || (0x2000..=0x206f).contains(&(c as u32)) && !(0x2010..=0x2027).contains(&(c as u32)) || c as u32 >= 0xd800) => {
            write!(s, "\\u{:04x}", c as u32)
        }
        c if c as u32 >= 0xe0000 => write!(s, "\\U{:08x}", c as u32),
        c => write!(s, "{c}"),
    };
}

/// Literal de texto o de bytes. `elige`: puede cambiar de comillas para no escapar.
fn cadena(v: &Valor, q: char, elige: bool) -> String {
    let mut s = String::new();
    let otra = |q: char| if q == '\'' { '"' } else { '\'' };
    match v {
        Valor::Txt(t) => {
            let q = if elige && t.contains(q) && !t.contains(otra(q)) { otra(q) } else { q };
            s.push(q);
            s.push_str(&escapa(t, q, false));
            s.push(q);
        }
        Valor::TxtRaro(t) => {
            s.push(q);
            for &u in t.iter() {
                match char::from_u32(u) {
                    Some(c) => escapa_c(&mut s, c, q, false),
                    None => {
                        let _ = write!(s, "\\u{u:04x}");
                    }
                }
            }
            s.push(q);
        }
        Valor::Bytes(t) => {
            let q = if elige && t.contains(&(q as u8)) && !t.contains(&(otra(q) as u8)) { otra(q) } else { q };
            s.push('b');
            s.push(q);
            for &b in t.iter() {
                let _ = match b {
                    b'\\' => write!(s, "\\\\"),
                    b'\n' => write!(s, "\\n"),
                    b'\r' => write!(s, "\\r"),
                    b'\t' => write!(s, "\\t"),
                    b if b == q as u8 => write!(s, "\\{q}"),
                    b' '..=b'~' => write!(s, "{}", b as char),
                    _ => write!(s, "\\x{b:02x}"),
                };
            }
            s.push(q);
        }
        _ => {}
    }
    s
}
