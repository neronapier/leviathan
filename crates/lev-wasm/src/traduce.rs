//! De la pila de operandos a expresiones y sentencias.
//!
//! Cada función se valida antes de cada instrucción, así que los tipos y alturas de pila son fiables.

use crate::desens;
use crate::ir::*;
use crate::modulo::*;
use std::borrow::Cow;
use wasmparser::{BlockType, FuncValidatorAllocations, MemArg, MemArgTarget, Operator};

/// Efectos de una expresión pendiente.
const LEE: u8 = 1;
const FALLA: u8 = 2;
const ESCRIBE: u8 = 4;

const HONDO_EXPR: u32 = 40;
pub const HONDO_BLOQUES: usize = 12_000;

struct En {
    x: Ex,
    ef: u8,
    vars: Vec<u32>,
    hondo: u32,
}

impl En {
    fn cte(x: Ex) -> En {
        En { x, ef: 0, vars: vec![], hondo: 0 }
    }
    fn es_cte(&self) -> bool {
        matches!(self.x, Ex::I32(_) | Ex::I64(_) | Ex::F32(_) | Ex::F64(_) | Ex::Var(V::Temp(_), _))
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Clase {
    Func,
    Bloque,
    Bucle,
    Si,
    Sino,
}

struct Ctl {
    clase: Clase,
    etiqueta: L,
    refs: u32,
    /// Variables que reciben los valores de un salto a la etiqueta.
    destino: Vec<(V, Ty)>,
    resultados: Vec<Ty>,
    altura: usize,
    cuerpo: Vec<S>,
    cond: Ex,
    entonces: Vec<S>,
    /// Parámetros del bloque, para restituirlos en el `else`.
    params: Vec<(V, Ty)>,
    muerto: bool,
    /// Ya era inalcanzable al empezar.
    nacido_muerto: bool,
}

pub struct Cuerpo {
    pub s: Vec<S>,
    pub params: Vec<Ty>,
    pub locales: Vec<Ty>,
    pub temps: Vec<Ty>,
    pub etiquetas: u32,
}

struct Tr<'m, 'a> {
    m: &'m Modulo<'a>,
    pila: Vec<En>,
    ctl: Vec<Ctl>,
    locales: Vec<Ty>,
    temps: Vec<Ty>,
    etiquetas: u32,
}

type R<T> = Result<T, String>;

pub fn traduce(m: &Modulo, f: &Funcion) -> R<Cuerpo> {
    let firma = m.tipo_func(f.valida.ty).ok_or("función sin firma")?;
    let params: Vec<Ty> = firma.params().iter().map(|t| ty(*t)).collect();
    let res: Vec<Ty> = firma.results().iter().map(|t| ty(*t)).collect();
    let copia = wasmparser::FuncToValidate { resources: f.valida.resources.clone(), index: f.valida.index, ty: f.valida.ty, features: f.valida.features };
    let mut val = copia.into_validator(FuncValidatorAllocations::default());
    let err = |e: wasmparser::Error| format!("función no válida: {e}");
    let mut locales = params.clone();
    let mut lr = f.cuerpo.get_locals_reader().map_err(err)?;
    for _ in 0..lr.get_count() {
        let pos = lr.original_position();
        let (n, t) = lr.read().map_err(err)?;
        val.define_locals(pos, n, t).map_err(err)?;
        // `define_locals` limita el total a 50 000.
        locales.extend(std::iter::repeat_n(ty(t), n as usize));
    }
    let mut t = Tr { m, pila: vec![], ctl: vec![], locales, temps: vec![], etiquetas: 0 };
    t.abre(Clase::Func, vec![], res.clone(), vec![], false);
    let mut fin = None;
    for x in f.cuerpo.get_operators_reader().map_err(err)?.into_iter_with_offsets() {
        let (op, d) = x.map_err(err)?;
        if fin.is_some() {
            return Err("código tras el final de la función".into());
        }
        let aridad = if t.ctl.last().is_some_and(|c| c.muerto) { None } else { op.operator_arity(&val.visitor(d)) };
        val.op(d, &op).map_err(err)?;
        let tipo = |k: usize| val.get_operand_type(k).flatten().map_or(Ty::Ref, ty);
        fin = t.op(&op, aridad, &tipo)?;
        // Tras un salto el validador acepta cualquier pila; si no, las dos deben coincidir.
        if fin.is_none() && !t.muerto() && t.pila.len() != val.operand_stack_height() as usize {
            return Err(format!("pila incoherente tras {}", desens::mnemonico(&op)));
        }
        if t.ctl.len() > HONDO_BLOQUES {
            return Err("anidamiento excesivo".into());
        }
    }
    let s = fin.ok_or("función sin final")?;
    Ok(Cuerpo { s, params, locales: t.locales, temps: t.temps, etiquetas: t.etiquetas })
}

fn acceso(a: &MemArg) -> R<u64> {
    match a.target {
        MemArgTarget::Memory(0) => Ok(a.offset),
        MemArgTarget::Memory(_) => Err("acceso a una memoria secundaria".into()),
        _ => Err("acceso a una tabla del recolector".into()),
    }
}

impl Tr<'_, '_> {
    fn temp(&mut self, t: Ty) -> V {
        self.temps.push(t);
        V::Temp(self.temps.len() as u32 - 1)
    }

    fn sale(&mut self, s: S) {
        if let Some(c) = self.ctl.last_mut() {
            c.cuerpo.push(s);
        }
    }

    fn base(&self) -> usize {
        self.ctl.last().map_or(0, |c| c.altura)
    }

    /// Fija en una variable el valor pendiente `i`.
    fn fija(&mut self, i: usize) {
        if self.pila[i].es_cte() {
            return;
        }
        let t = self.pila[i].x.ty();
        let v = self.temp(t);
        let x = std::mem::replace(&mut self.pila[i], En::cte(Ex::Var(v, t))).x;
        self.sale(S::Pon(v, x));
    }

    /// Va a evaluarse ahora algo con efectos `ef` (y quizá a escribir un local): lo pendiente que
    /// no conmute con ello se evalúa antes, en orden.
    fn prepara(&mut self, ef: u8, local: Option<u32>) {
        for i in self.base()..self.pila.len() {
            let p = &self.pila[i];
            let choca = p.ef & ESCRIBE != 0 && ef != 0 || ef & ESCRIBE != 0 && p.ef != 0 || local.is_some_and(|l| p.vars.contains(&l));
            if choca {
                self.fija(i);
            }
        }
    }

    fn fija_todo(&mut self) {
        for i in self.base()..self.pila.len() {
            self.fija(i);
        }
    }

    /// Antes de un salto condicional: lo que puede fallar o escribir no puede quedar para después.
    fn fija_efectos(&mut self) {
        for i in self.base()..self.pila.len() {
            if self.pila[i].ef & (FALLA | ESCRIBE) != 0 {
                self.fija(i);
            }
        }
    }

    fn saca(&mut self) -> R<En> {
        if self.pila.len() <= self.base() {
            return Err("pila incoherente".into());
        }
        self.pila.pop().ok_or_else(|| "pila incoherente".into())
    }

    fn saca_n(&mut self, n: usize) -> R<Vec<En>> {
        if self.pila.len() < self.base() + n {
            return Err("pila incoherente".into());
        }
        Ok(self.pila.split_off(self.pila.len() - n))
    }

    fn mete(&mut self, x: Ex, ef: u8, de: &[&En]) {
        let mut vars: Vec<u32> = de.iter().flat_map(|e| e.vars.iter().copied()).collect();
        vars.sort_unstable();
        vars.dedup();
        let ef = de.iter().fold(ef, |a, e| a | e.ef);
        let hondo = 1 + de.iter().map(|e| e.hondo).max().unwrap_or(0);
        self.prepara(ef, None);
        self.pila.push(En { x, ef, vars, hondo });
        if hondo > HONDO_EXPR || self.pila[self.pila.len() - 1].vars.len() > 64 {
            self.fija(self.pila.len() - 1);
        }
    }

    fn un(&mut self, f: impl FnOnce(Box<Ex>) -> Ex, ef: u8) -> R<()> {
        let mut a = self.saca()?;
        let x = f(Box::new(a.x.toma()));
        self.mete(x, ef, &[&a]);
        Ok(())
    }

    fn bin(&mut self, o: Bo, t: Ty) -> R<()> {
        let (mut b, mut a) = (self.saca()?, self.saca()?);
        let entera = matches!(o, Bo::DivS | Bo::DivU | Bo::RemS | Bo::RemU);
        // Con divisor constante distinto de 0 y -1 la división no puede fallar.
        let segura = matches!(b.x, Ex::I32(k) if k != 0 && k != -1) || matches!(b.x, Ex::I64(k) if k != 0 && k != -1);
        let ef = if entera && !segura { FALLA } else { 0 };
        let x = Ex::Bin(o, t, Box::new(a.x.toma()), Box::new(b.x.toma()));
        self.mete(x, ef, &[&a, &b]);
        Ok(())
    }

    fn func(&mut self, n: impl Into<Cow<'static, str>>, args: usize, t: Ty, ef: u8) -> R<()> {
        let mut v = self.saca_n(args)?;
        let xs = v.iter_mut().map(|e| e.x.toma()).collect();
        self.mete(Ex::Fn(n.into(), xs, t), ef, &v.iter().collect::<Vec<_>>());
        Ok(())
    }

    /// Sentencia con efectos cuyos operandos ya salieron de la pila.
    fn hace(&mut self, ops: &[&En], ef: u8, s: S) {
        self.prepara(ops.iter().fold(ef, |a, e| a | e.ef), None);
        self.sale(s);
    }

    fn carga(&mut self, a: &MemArg, m: &'static str, t: Ty) -> R<()> {
        let d = acceso(a)?;
        self.un(|x| Ex::Carga(m, x, d, t), LEE | FALLA)
    }

    fn guarda(&mut self, a: &MemArg, m: &'static str) -> R<()> {
        let d = acceso(a)?;
        let (mut v, mut p) = (self.saca()?, self.saca()?);
        // En C no hay orden entre el destino y el valor: lo que escribe va antes.
        if (v.ef | p.ef) & ESCRIBE != 0 {
            self.prepara(v.ef | p.ef, None);
            self.pila.extend([p, v]);
            let k = self.pila.len();
            self.fija(k - 2);
            self.fija(k - 1);
            (v, p) = (self.saca()?, self.saca()?);
        }
        let s = S::Guarda(m, p.x.toma(), d, v.x.toma());
        self.hace(&[&p, &v], ESCRIBE | FALLA, s);
        Ok(())
    }

    fn descarta(&mut self, v: Vec<En>) {
        for e in v {
            if e.ef & (FALLA | ESCRIBE) != 0 {
                self.sale(S::Ex(e.x));
            }
        }
    }

    fn abre(&mut self, clase: Clase, params: Vec<(V, Ty)>, resultados: Vec<Ty>, destino: Vec<(V, Ty)>, muerto: bool) {
        let etiqueta = self.etiquetas;
        self.etiquetas += 1;
        self.ctl.push(Ctl {
            clase,
            etiqueta,
            refs: 0,
            destino,
            resultados,
            altura: self.pila.len(),
            cuerpo: vec![],
            cond: Ex::nada(),
            entonces: vec![],
            params,
            muerto,
            nacido_muerto: muerto,
        });
    }

    fn firma(&self, b: BlockType) -> R<(Vec<Ty>, Vec<Ty>)> {
        Ok(match b {
            BlockType::Empty => (vec![], vec![]),
            BlockType::Type(t) => (vec![], vec![ty(t)]),
            BlockType::FuncType(t) => {
                let f = self.m.tipo_func(t).ok_or("tipo de bloque desconocido")?;
                (f.params().iter().map(|t| ty(*t)).collect(), f.results().iter().map(|t| ty(*t)).collect())
            }
        })
    }

    fn bloque(&mut self, clase: Clase, b: BlockType) -> R<()> {
        let (ps, rs) = self.firma(b)?;
        if self.muerto() {
            self.abre(clase, vec![], rs, vec![], true);
            return Ok(());
        }
        let mut cond = None;
        if clase == Clase::Si {
            let c = self.saca()?;
            // Lo pendiente se evalúa antes que la condición.
            self.fija_todo();
            cond = Some(c.x);
        } else {
            self.fija_todo();
        }
        let args = self.saca_n(ps.len())?;
        let mut params = vec![];
        for (e, t) in args.into_iter().zip(ps) {
            let v = self.temp(t);
            self.sale(S::Pon(v, e.x));
            params.push((v, t));
        }
        let destino = if clase == Clase::Bucle { params.clone() } else { rs.iter().map(|t| (self.temp(*t), *t)).collect() };
        self.abre(clase, params.clone(), rs, destino, false);
        if let (Some(c), Some(k)) = (cond, self.ctl.last_mut()) {
            k.cond = c;
        }
        self.mete_vars(&params);
        Ok(())
    }

    fn mete_vars(&mut self, v: &[(V, Ty)]) {
        self.pila.extend(v.iter().map(|(v, t)| En::cte(Ex::Var(*v, *t))));
    }

    fn muerto(&self) -> bool {
        self.ctl.last().is_some_and(|c| c.muerto)
    }

    fn mata(&mut self) {
        let b = self.base();
        self.pila.truncate(b);
        if let Some(c) = self.ctl.last_mut() {
            c.muerto = true;
        }
    }

    /// Sentencias que llevan `vals` a la etiqueta `k` y saltan.
    fn salto(&mut self, k: u32, vals: Vec<Ex>) -> R<Vec<S>> {
        let i = self.ctl.len().checked_sub(1 + k as usize).ok_or("salto fuera de la función")?;
        if i == 0 {
            return Ok(vec![S::Retorna(vals)]);
        }
        self.ctl[i].refs += 1;
        let destino = self.ctl[i].destino.clone();
        let mut out = vec![];
        self.reparte(&destino, vals, &mut out);
        out.push(S::Salta(self.ctl[i].etiqueta));
        Ok(out)
    }

    /// Asignación simultánea.
    fn reparte(&mut self, destino: &[(V, Ty)], mut vals: Vec<Ex>, out: &mut Vec<S>) {
        let cruza = destino.len() > 1 && vals.iter().enumerate().any(|(i, x)| destino.iter().enumerate().any(|(j, d)| j != i && usa(x, d.0)));
        if cruza {
            for x in &mut vals {
                let t = x.ty();
                let v = self.temp(t);
                out.push(S::Pon(v, std::mem::replace(x, Ex::Var(v, t))));
            }
        }
        for (d, x) in destino.iter().zip(vals) {
            if x != Ex::Var(d.0, d.1) {
                out.push(S::Pon(d.0, x));
            }
        }
    }

    fn aridad(&self, k: u32) -> R<usize> {
        let i = self.ctl.len().checked_sub(1 + k as usize).ok_or("salto fuera de la función")?;
        Ok(if i == 0 { self.ctl[0].resultados.len() } else { self.ctl[i].destino.len() })
    }

    fn llama(&mut self, firma: (Vec<Ty>, Vec<Ty>), hace: impl FnOnce(Vec<Ex>, Ty) -> Ex, tipo: u32, indice: Option<En>, cola: bool) -> R<()> {
        let mut v = self.saca_n(firma.0.len())?;
        let xs = v.iter_mut().map(|e| e.x.toma()).collect();
        v.extend(indice);
        let r = hace(xs, firma.1.first().copied().unwrap_or(Ty::I32));
        let ef = LEE | FALLA | ESCRIBE;
        let ops: Vec<&En> = v.iter().collect();
        if firma.1.len() == 1 && !cola {
            self.mete(r, ef, &ops);
            return Ok(());
        }
        if cola {
            if firma.1.len() <= 1 {
                let resto = self.saca_n(self.pila.len() - self.base())?;
                self.descarta(resto);
                if firma.1.is_empty() {
                    self.sale(S::Ex(r));
                    self.sale(S::Retorna(vec![]));
                } else {
                    self.sale(S::Retorna(vec![r]));
                }
                self.mata();
                return Ok(());
            }
        }
        if firma.1.is_empty() {
            self.hace(&ops, ef, S::Ex(r));
            return Ok(());
        }
        let ts: Vec<(V, Ty)> = firma.1.iter().map(|t| (self.temp(*t), *t)).collect();
        self.hace(&ops, ef, S::Varios(ts.clone(), r, tipo));
        self.mete_vars(&ts);
        if cola {
            self.retorna()?;
        }
        Ok(())
    }

    fn retorna(&mut self) -> R<()> {
        let n = self.ctl[0].resultados.len();
        let mut v = self.saca_n(n)?;
        let resto = self.saca_n(self.pila.len() - self.base())?;
        self.descarta(resto);
        let xs = v.iter_mut().map(|e| e.x.toma()).collect();
        self.sale(S::Retorna(xs));
        self.mata();
        Ok(())
    }

    /// Final de un brazo o bloque: deja los resultados en `destino`.
    fn cierra(&mut self) -> R<()> {
        if self.muerto() {
            return Ok(());
        }
        let (n, b) = (self.ctl[self.ctl.len() - 1].resultados.len(), self.base());
        if self.pila.len() != b + n {
            return Err("pila incoherente al cerrar un bloque".into());
        }
        let destino = self.ctl[self.ctl.len() - 1].destino.clone();
        let vals = self.saca_n(n)?.into_iter().map(|e| e.x).collect();
        let mut out = vec![];
        self.reparte(&destino, vals, &mut out);
        out.into_iter().for_each(|s| self.sale(s));
        Ok(())
    }

    fn fin(&mut self) -> R<Option<Vec<S>>> {
        let c = self.ctl.last().ok_or("final sin bloque")?;
        if c.nacido_muerto {
            self.ctl.pop();
            return Ok(None);
        }
        let clase = c.clase;
        match clase {
            Clase::Func => {
                if !c.muerto {
                    self.retorna()?;
                }
                return Ok(Some(std::mem::take(&mut self.ctl[0].cuerpo)));
            }
            Clase::Bloque | Clase::Bucle if c.refs == 0 && !c.muerto => {
                // Sin saltos a la etiqueta, el bloque no existe: sus valores siguen pendientes.
                if let Some(c) = self.ctl.pop() {
                    c.cuerpo.into_iter().for_each(|s| self.sale(s));
                }
                return Ok(None);
            }
            Clase::Bucle => {
                if !c.muerto && !c.resultados.is_empty() {
                    let rs: Vec<(V, Ty)> = c.resultados.clone().into_iter().map(|t| (self.temp(t), t)).collect();
                    let k = self.ctl.len() - 1;
                    self.ctl[k].destino = rs;
                    self.cierra()?;
                }
            }
            Clase::Si if !c.params.is_empty() => {
                // Sin `else`, los parámetros pasan tal cual.
                self.sino()?;
                return self.fin();
            }
            _ => self.cierra()?,
        }
        let Some(c) = self.ctl.pop() else { return Err("final sin bloque".into()) };
        self.pila.truncate(c.altura);
        let sale = !c.muerto || c.refs > 0 && clase != Clase::Bucle || clase == Clase::Si || clase == Clase::Sino;
        match clase {
            Clase::Bucle => self.sale(if c.refs > 0 { S::Bucle(c.etiqueta, c.cuerpo) } else { S::Bloque(c.etiqueta, c.cuerpo) }),
            Clase::Si | Clase::Sino => {
                let (a, b) = if clase == Clase::Si { (c.cuerpo, vec![]) } else { (c.entonces, c.cuerpo) };
                let s = S::Si(c.cond, a, b);
                self.sale(if c.refs > 0 { S::Bloque(c.etiqueta, vec![s]) } else { s });
            }
            _ => self.sale(S::Bloque(c.etiqueta, c.cuerpo)),
        }
        if sale {
            let d = if clase == Clase::Bucle && c.resultados.is_empty() { vec![] } else { c.destino };
            self.mete_vars(&d);
        } else {
            self.mata();
        }
        Ok(None)
    }

    fn sino(&mut self) -> R<()> {
        let c = self.ctl.last().ok_or("else sin if")?;
        if c.nacido_muerto {
            return Ok(());
        }
        self.cierra()?;
        let k = self.ctl.len() - 1;
        let c = &mut self.ctl[k];
        c.entonces = std::mem::take(&mut c.cuerpo);
        c.clase = Clase::Sino;
        c.muerto = false;
        let (alt, params) = (c.altura, c.params.clone());
        self.pila.truncate(alt);
        self.mete_vars(&params);
        Ok(())
    }

    fn op(&mut self, op: &Operator, aridad: Option<(u32, u32)>, tipo: &dyn Fn(usize) -> Ty) -> R<Option<Vec<S>>> {
        use Operator as O;
        use Ty::*;
        match op {
            O::Block { blockty } => return self.bloque(Clase::Bloque, *blockty).map(|_| None),
            O::Loop { blockty } => return self.bloque(Clase::Bucle, *blockty).map(|_| None),
            O::If { blockty } => return self.bloque(Clase::Si, *blockty).map(|_| None),
            O::Else => return self.sino().map(|_| None),
            O::End => return self.fin(),
            // También en código inalcanzable: abren y cierran bloques.
            O::Try { .. } | O::TryTable { .. } | O::Catch { .. } | O::CatchAll | O::Delegate { .. } | O::Throw { .. } | O::ThrowRef | O::Rethrow { .. } => return Err("manejo de excepciones no admitido".into()),
            _ => {}
        }
        if self.muerto() {
            return Ok(None);
        }
        match op {
            O::Nop => {}
            O::Unreachable => {
                let resto = self.saca_n(self.pila.len() - self.base())?;
                self.descarta(resto);
                self.sale(S::Trampa);
                self.mata();
            }
            O::Br { relative_depth } => {
                let n = self.aridad(*relative_depth)?;
                let v = self.saca_n(n)?;
                let resto = self.saca_n(self.pila.len() - self.base())?;
                self.descarta(resto);
                let s = self.salto(*relative_depth, v.into_iter().map(|e| e.x).collect())?;
                s.into_iter().for_each(|s| self.sale(s));
                self.mata();
            }
            O::BrIf { relative_depth } => {
                let c = self.saca()?;
                let n = self.aridad(*relative_depth)?;
                // Los valores que lleva el salto siguen en la pila si no se da.
                self.fija_efectos();
                self.prepara(c.ef, None);
                if self.pila.len() < self.base() + n {
                    return Err("pila incoherente".into());
                }
                for i in (self.pila.len() - n)..self.pila.len() {
                    self.fija(i);
                }
                let vals = self.pila[self.pila.len() - n..].iter().map(|e| e.x.clone()).collect();
                let s = self.salto(*relative_depth, vals)?;
                self.sale(S::Si(c.x, s, vec![]));
            }
            O::BrTable { targets } => {
                let mut c = self.saca()?;
                let n = self.aridad(targets.default())?;
                self.fija_efectos();
                self.prepara(c.ef, None);
                if self.pila.len() < self.base() + n {
                    return Err("pila incoherente".into());
                }
                for i in (self.pila.len() - n)..self.pila.len() {
                    self.fija(i);
                }
                let vals: Vec<Ex> = self.saca_n(n)?.into_iter().map(|e| e.x).collect();
                let mut casos: Vec<(u32, CasoS)> = vec![];
                let mut idx = std::collections::HashMap::new();
                let todos = targets.targets().map(|t| t.map_err(|e| e.to_string())).collect::<R<Vec<u32>>>()?;
                for (i, k) in todos.into_iter().map(Some).chain([None]).enumerate() {
                    let d = k.unwrap_or(targets.default());
                    let j = *idx.entry(d).or_insert(casos.len());
                    if j == casos.len() {
                        casos.push((d, CasoS { vals: vec![], defecto: false, cuerpo: vec![], cae: false }));
                    }
                    if k.is_some() { casos[j].1.vals.push(i as u32) } else { casos[j].1.defecto = true }
                }
                let mut v = vec![];
                for (d, mut k) in casos {
                    if k.defecto {
                        k.vals.clear();
                    }
                    k.cuerpo = self.salto(d, vals.clone())?;
                    v.push(k);
                }
                self.sale(S::Conmuta(c.x.toma(), v));
                self.mata();
            }
            O::Return => self.retorna()?,
            O::Call { function_index: f } | O::ReturnCall { function_index: f } => {
                let t = *self.m.funcs.get(*f as usize).ok_or("función desconocida")?;
                let firma = self.firma(BlockType::FuncType(t))?;
                self.llama(firma, |v, t| Ex::Llama(*f, v, t), t, None, matches!(op, O::ReturnCall { .. }))?;
            }
            O::CallIndirect { type_index: t, table_index: k } | O::ReturnCallIndirect { type_index: t, table_index: k } => {
                let mut i = self.saca()?;
                let firma = self.firma(BlockType::FuncType(*t))?;
                let x = i.x.toma();
                self.llama(firma, |v, r| Ex::Indirecta(*k, *t, Box::new(x), v, r), *t, Some(i), matches!(op, O::ReturnCallIndirect { .. }))?;
            }
            O::Drop => {
                let e = self.saca()?;
                if e.ef & (FALLA | ESCRIBE) != 0 {
                    self.prepara(e.ef, None);
                    self.sale(S::Ex(e.x));
                }
            }
            O::Select | O::TypedSelect { .. } => {
                let mut c = self.saca()?;
                let k = self.pila.len();
                if k < self.base() + 2 {
                    return Err("pila incoherente".into());
                }
                // Los dos valores se evalúan siempre.
                for i in [k - 2, k - 1] {
                    if self.pila[i].ef & (FALLA | ESCRIBE) != 0 {
                        for j in self.base()..i {
                            if self.pila[j].ef & ESCRIBE != 0 || self.pila[i].ef & ESCRIBE != 0 && self.pila[j].ef != 0 {
                                self.fija(j);
                            }
                        }
                        self.fija(i);
                    }
                }
                let (mut b, mut a) = (self.saca()?, self.saca()?);
                let x = Ex::Sel(Box::new(condicion(c.x.toma())), Box::new(a.x.toma()), Box::new(b.x.toma()));
                self.mete(x, 0, &[&a, &b, &c]);
            }
            O::LocalGet { local_index: l } => {
                let t = *self.locales.get(*l as usize).ok_or("local desconocido")?;
                self.pila.push(En { x: Ex::Var(V::Local(*l), t), ef: 0, vars: vec![*l], hondo: 0 });
            }
            O::LocalSet { local_index: l } | O::LocalTee { local_index: l } => {
                let e = self.saca()?;
                let t = *self.locales.get(*l as usize).ok_or("local desconocido")?;
                self.prepara(e.ef, Some(*l));
                if e.x != Ex::Var(V::Local(*l), t) {
                    self.sale(S::Pon(V::Local(*l), e.x));
                }
                if matches!(op, O::LocalTee { .. }) {
                    self.pila.push(En { x: Ex::Var(V::Local(*l), t), ef: 0, vars: vec![*l], hondo: 0 });
                }
            }
            O::GlobalGet { global_index: g } => {
                let t = self.m.globs.get(*g as usize).ok_or("global desconocido")?;
                self.mete(Ex::Glob(*g, ty(t.content_type)), LEE, &[]);
            }
            O::GlobalSet { global_index: g } => {
                let mut e = self.saca()?;
                let s = S::PonGlob(*g, e.x.toma());
                self.hace(&[&e], ESCRIBE, s);
            }
            O::I32Const { value } => self.pila.push(En::cte(Ex::I32(*value))),
            O::I64Const { value } => self.pila.push(En::cte(Ex::I64(*value))),
            O::F32Const { value } => self.pila.push(En::cte(Ex::F32(value.bits()))),
            O::F64Const { value } => self.pila.push(En::cte(Ex::F64(value.bits()))),

            O::I32Load { memarg } => self.carga(memarg, "M_I32", I32)?,
            O::I64Load { memarg } => self.carga(memarg, "M_I64", I64)?,
            O::F32Load { memarg } => self.carga(memarg, "M_F32", F32)?,
            O::F64Load { memarg } => self.carga(memarg, "M_F64", F64)?,
            O::I32Load8S { memarg } => self.carga(memarg, "M_I8", I32)?,
            O::I32Load8U { memarg } => self.carga(memarg, "M_U8", I32)?,
            O::I32Load16S { memarg } => self.carga(memarg, "M_I16", I32)?,
            O::I32Load16U { memarg } => self.carga(memarg, "M_U16", I32)?,
            O::I64Load8S { memarg } => self.carga(memarg, "M_I8", I64)?,
            O::I64Load8U { memarg } => self.carga(memarg, "M_U8", I64)?,
            O::I64Load16S { memarg } => self.carga(memarg, "M_I16", I64)?,
            O::I64Load16U { memarg } => self.carga(memarg, "M_U16", I64)?,
            O::I64Load32S { memarg } => self.carga(memarg, "M_I32", I64)?,
            O::I64Load32U { memarg } => self.carga(memarg, "M_U32", I64)?,
            O::I32Store { memarg } => self.guarda(memarg, "M_I32")?,
            O::I64Store { memarg } => self.guarda(memarg, "M_I64")?,
            O::F32Store { memarg } => self.guarda(memarg, "M_F32")?,
            O::F64Store { memarg } => self.guarda(memarg, "M_F64")?,
            O::I32Store8 { memarg } | O::I64Store8 { memarg } => self.guarda(memarg, "M_U8")?,
            O::I32Store16 { memarg } | O::I64Store16 { memarg } => self.guarda(memarg, "M_U16")?,
            O::I64Store32 { memarg } => self.guarda(memarg, "M_U32")?,

            O::I32Eqz | O::I64Eqz => self.un(Ex::No, 0)?,
            O::I32Eq => self.bin(Bo::Ig, I32)?,
            O::I32Ne => self.bin(Bo::Dis, I32)?,
            O::I32LtS => self.bin(Bo::MeS, I32)?,
            O::I32LtU => self.bin(Bo::MeU, I32)?,
            O::I32GtS => self.bin(Bo::MaS, I32)?,
            O::I32GtU => self.bin(Bo::MaU, I32)?,
            O::I32LeS => self.bin(Bo::MeIS, I32)?,
            O::I32LeU => self.bin(Bo::MeIU, I32)?,
            O::I32GeS => self.bin(Bo::MaIS, I32)?,
            O::I32GeU => self.bin(Bo::MaIU, I32)?,
            O::I64Eq => self.bin(Bo::Ig, I64)?,
            O::I64Ne => self.bin(Bo::Dis, I64)?,
            O::I64LtS => self.bin(Bo::MeS, I64)?,
            O::I64LtU => self.bin(Bo::MeU, I64)?,
            O::I64GtS => self.bin(Bo::MaS, I64)?,
            O::I64GtU => self.bin(Bo::MaU, I64)?,
            O::I64LeS => self.bin(Bo::MeIS, I64)?,
            O::I64LeU => self.bin(Bo::MeIU, I64)?,
            O::I64GeS => self.bin(Bo::MaIS, I64)?,
            O::I64GeU => self.bin(Bo::MaIU, I64)?,
            O::F32Eq => self.bin(Bo::Ig, F32)?,
            O::F32Ne => self.bin(Bo::Dis, F32)?,
            O::F32Lt => self.bin(Bo::MeS, F32)?,
            O::F32Gt => self.bin(Bo::MaS, F32)?,
            O::F32Le => self.bin(Bo::MeIS, F32)?,
            O::F32Ge => self.bin(Bo::MaIS, F32)?,
            O::F64Eq => self.bin(Bo::Ig, F64)?,
            O::F64Ne => self.bin(Bo::Dis, F64)?,
            O::F64Lt => self.bin(Bo::MeS, F64)?,
            O::F64Gt => self.bin(Bo::MaS, F64)?,
            O::F64Le => self.bin(Bo::MeIS, F64)?,
            O::F64Ge => self.bin(Bo::MaIS, F64)?,

            O::I32Add => self.bin(Bo::Mas, I32)?,
            O::I32Sub => self.bin(Bo::Menos, I32)?,
            O::I32Mul => self.bin(Bo::Por, I32)?,
            O::I32DivS => self.bin(Bo::DivS, I32)?,
            O::I32DivU => self.bin(Bo::DivU, I32)?,
            O::I32RemS => self.bin(Bo::RemS, I32)?,
            O::I32RemU => self.bin(Bo::RemU, I32)?,
            O::I32And => self.bin(Bo::Y, I32)?,
            O::I32Or => self.bin(Bo::O, I32)?,
            O::I32Xor => self.bin(Bo::X, I32)?,
            O::I32Shl => self.bin(Bo::Shl, I32)?,
            O::I32ShrS => self.bin(Bo::ShrS, I32)?,
            O::I32ShrU => self.bin(Bo::ShrU, I32)?,
            O::I64Add => self.bin(Bo::Mas, I64)?,
            O::I64Sub => self.bin(Bo::Menos, I64)?,
            O::I64Mul => self.bin(Bo::Por, I64)?,
            O::I64DivS => self.bin(Bo::DivS, I64)?,
            O::I64DivU => self.bin(Bo::DivU, I64)?,
            O::I64RemS => self.bin(Bo::RemS, I64)?,
            O::I64RemU => self.bin(Bo::RemU, I64)?,
            O::I64And => self.bin(Bo::Y, I64)?,
            O::I64Or => self.bin(Bo::O, I64)?,
            O::I64Xor => self.bin(Bo::X, I64)?,
            O::I64Shl => self.bin(Bo::Shl, I64)?,
            O::I64ShrS => self.bin(Bo::ShrS, I64)?,
            O::I64ShrU => self.bin(Bo::ShrU, I64)?,
            O::F32Add => self.bin(Bo::Mas, F32)?,
            O::F32Sub => self.bin(Bo::Menos, F32)?,
            O::F32Mul => self.bin(Bo::Por, F32)?,
            O::F32Div => self.bin(Bo::Div, F32)?,
            O::F64Add => self.bin(Bo::Mas, F64)?,
            O::F64Sub => self.bin(Bo::Menos, F64)?,
            O::F64Mul => self.bin(Bo::Por, F64)?,
            O::F64Div => self.bin(Bo::Div, F64)?,

            O::I32Clz => self.func("w_clz32", 1, I32, 0)?,
            O::I32Ctz => self.func("w_ctz32", 1, I32, 0)?,
            O::I32Popcnt => self.func("w_popcnt32", 1, I32, 0)?,
            O::I32Rotl => self.func("w_rotl32", 2, I32, 0)?,
            O::I32Rotr => self.func("w_rotr32", 2, I32, 0)?,
            O::I64Clz => self.func("w_clz64", 1, I64, 0)?,
            O::I64Ctz => self.func("w_ctz64", 1, I64, 0)?,
            O::I64Popcnt => self.func("w_popcnt64", 1, I64, 0)?,
            O::I64Rotl => self.func("w_rotl64", 2, I64, 0)?,
            O::I64Rotr => self.func("w_rotr64", 2, I64, 0)?,
            O::F32Abs => self.func("fabsf", 1, F32, 0)?,
            O::F32Ceil => self.func("ceilf", 1, F32, 0)?,
            O::F32Floor => self.func("floorf", 1, F32, 0)?,
            O::F32Trunc => self.func("truncf", 1, F32, 0)?,
            O::F32Nearest => self.func("rintf", 1, F32, 0)?,
            O::F32Sqrt => self.func("sqrtf", 1, F32, 0)?,
            O::F32Min => self.func("w_min32", 2, F32, 0)?,
            O::F32Max => self.func("w_max32", 2, F32, 0)?,
            O::F32Copysign => self.func("copysignf", 2, F32, 0)?,
            O::F64Abs => self.func("fabs", 1, F64, 0)?,
            O::F64Ceil => self.func("ceil", 1, F64, 0)?,
            O::F64Floor => self.func("floor", 1, F64, 0)?,
            O::F64Trunc => self.func("trunc", 1, F64, 0)?,
            O::F64Nearest => self.func("rint", 1, F64, 0)?,
            O::F64Sqrt => self.func("sqrt", 1, F64, 0)?,
            O::F64Min => self.func("w_min64", 2, F64, 0)?,
            O::F64Max => self.func("w_max64", 2, F64, 0)?,
            O::F64Copysign => self.func("copysign", 2, F64, 0)?,
            O::F32Neg | O::F64Neg => self.un(Ex::Neg, 0)?,

            O::I32WrapI64 => self.un(|a| Ex::Conv(Conv::Recorta, a), 0)?,
            O::I64ExtendI32S => self.un(|a| Ex::Conv(Conv::ExtS, a), 0)?,
            O::I64ExtendI32U => self.un(|a| Ex::Conv(Conv::ExtU, a), 0)?,
            O::F32ConvertI32S | O::F32ConvertI64S => self.un(|a| Ex::Conv(Conv::AFlotaS(F32), a), 0)?,
            O::F32ConvertI32U | O::F32ConvertI64U => self.un(|a| Ex::Conv(Conv::AFlotaU(F32), a), 0)?,
            O::F64ConvertI32S | O::F64ConvertI64S => self.un(|a| Ex::Conv(Conv::AFlotaS(F64), a), 0)?,
            O::F64ConvertI32U | O::F64ConvertI64U => self.un(|a| Ex::Conv(Conv::AFlotaU(F64), a), 0)?,
            O::F32DemoteF64 => self.un(|a| Ex::Conv(Conv::Flota(F32), a), 0)?,
            O::F64PromoteF32 => self.un(|a| Ex::Conv(Conv::Flota(F64), a), 0)?,
            O::I32TruncF32S => self.func("w_i32_de_f32", 1, I32, FALLA)?,
            O::I32TruncF32U => self.func("w_u32_de_f32", 1, I32, FALLA)?,
            O::I32TruncF64S => self.func("w_i32_de_f64", 1, I32, FALLA)?,
            O::I32TruncF64U => self.func("w_u32_de_f64", 1, I32, FALLA)?,
            O::I64TruncF32S => self.func("w_i64_de_f32", 1, I64, FALLA)?,
            O::I64TruncF32U => self.func("w_u64_de_f32", 1, I64, FALLA)?,
            O::I64TruncF64S => self.func("w_i64_de_f64", 1, I64, FALLA)?,
            O::I64TruncF64U => self.func("w_u64_de_f64", 1, I64, FALLA)?,
            O::I32TruncSatF32S => self.func("w_i32_sat_f32", 1, I32, 0)?,
            O::I32TruncSatF32U => self.func("w_u32_sat_f32", 1, I32, 0)?,
            O::I32TruncSatF64S => self.func("w_i32_sat_f64", 1, I32, 0)?,
            O::I32TruncSatF64U => self.func("w_u32_sat_f64", 1, I32, 0)?,
            O::I64TruncSatF32S => self.func("w_i64_sat_f32", 1, I64, 0)?,
            O::I64TruncSatF32U => self.func("w_u64_sat_f32", 1, I64, 0)?,
            O::I64TruncSatF64S => self.func("w_i64_sat_f64", 1, I64, 0)?,
            O::I64TruncSatF64U => self.func("w_u64_sat_f64", 1, I64, 0)?,
            O::I32ReinterpretF32 => self.func("w_bits_f32", 1, I32, 0)?,
            O::I64ReinterpretF64 => self.func("w_bits_f64", 1, I64, 0)?,
            O::F32ReinterpretI32 => self.func("w_f32_bits", 1, F32, 0)?,
            O::F64ReinterpretI64 => self.func("w_f64_bits", 1, F64, 0)?,
            O::I32Extend8S => self.func("(int8_t)", 1, I32, 0)?,
            O::I32Extend16S => self.func("(int16_t)", 1, I32, 0)?,
            O::I64Extend8S => self.func("(int8_t)", 1, I64, 0)?,
            O::I64Extend16S => self.func("(int16_t)", 1, I64, 0)?,
            O::I64Extend32S => self.func("(int32_t)", 1, I64, 0)?,

            O::MemorySize { mem: 0 } => self.func("w_paginas", 0, tipo(0), LEE)?,
            O::MemoryGrow { mem: 0 } => self.func("w_crece", 1, tipo(0), LEE | ESCRIBE)?,
            O::MemoryCopy { dst_mem: 0, src_mem: 0 } => self.sent_func("w_copia", 3)?,
            O::MemoryFill { mem: 0 } => self.sent_func("w_rellena", 3)?,
            O::MemoryInit { data_index, mem: 0 } => self.sent_func(format!("w_copia_dato_{data_index}"), 3)?,
            O::DataDrop { data_index } => self.sent_func(format!("w_suelta_dato_{data_index}"), 0)?,
            O::RefNull { .. } => self.pila.push(En::cte(Ex::Fn("w_nula".into(), vec![], Ref))),
            O::RefIsNull => self.func("w_es_nula", 1, I32, 0)?,
            O::RefFunc { function_index: f } => {
                let n = self.m.c_func.get(*f as usize).ok_or("función desconocida")?;
                let t = self.m.canon(self.m.funcs[*f as usize]);
                self.pila.push(En::cte(Ex::Fn(format!("w_ref({t}, {n})").into(), vec![], Ref)));
            }

            // Instrucciones sin operador en C: se escriben como funciones con su nombre.
            o => {
                let n = crate::desens::mnemonico(o);
                let salta = ["br_", "resume", "suspend", "switch", "return_call", "call_ref", "cont_"].iter().any(|p| n.starts_with(p));
                let Some((ent, sal)) = aridad.filter(|_| !salta) else { return Err(format!("instrucción {n} no admitida")) };
                let n = nombre_func(&n);
                match sal {
                    0 => self.sent_func(n, ent as usize)?,
                    1 => self.func(n, ent as usize, tipo(0), LEE | FALLA | ESCRIBE)?,
                    _ => return Err(format!("instrucción {n} no admitida")),
                }
            }
        }
        Ok(None)
    }

    fn sent_func(&mut self, n: impl Into<Cow<'static, str>>, args: usize) -> R<()> {
        let mut v = self.saca_n(args)?;
        let xs = v.iter_mut().map(|e| e.x.toma()).collect();
        self.hace(&v.iter().collect::<Vec<_>>(), LEE | FALLA | ESCRIBE, S::Ex(Ex::Fn(n.into(), xs, Ty::I32)));
        Ok(())
    }
}

/// `i32x4_add` o `v128_load{offset: 16}` como nombre de función de C, con los inmediatos detrás.
fn nombre_func(n: &str) -> String {
    let (n, resto) = n.split_once(' ').unwrap_or((n, ""));
    let mut r = n.replace('.', "_");
    let mut num = String::new();
    for t in resto.split([',', '{', '(', '[']) {
        let (k, v) = t.split_once(':').unwrap_or(("", t));
        if k.trim() == "max_align" || k.trim() == "align" {
            continue;
        }
        let v: String = v.chars().filter(|c| c.is_ascii_alphanumeric()).collect();
        if !v.is_empty() {
            num.push('_');
            num.push_str(&v);
        }
    }
    r.push_str(&num);
    r
}

pub fn usa(x: &Ex, v: V) -> bool {
    matches!(x, Ex::Var(w, _) if *w == v) || x.hijos().into_iter().any(|h| usa(h, v))
}

