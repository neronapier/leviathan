//! Ejecución simbólica de un bloque lineal: de instrucciones a sentencias y expresiones.

use crate::ast::*;
use crate::instr::*;
use crate::marshal::{Codigo, Valor};
use std::sync::Arc;

/// Valor de la pila simbólica.
#[derive(Clone, Debug)]
pub struct V {
    pub e: E,
    /// Orden de evaluación.
    pub n: u32,
    /// Si es copia de otro valor (DUP), el orden del original.
    pub d: u32,
    /// Comparación encadenada aún abierta.
    pub cad: bool,
    /// Bucle al que pertenece un iterador (nodo + 1).
    pub bucle: u32,
}

struct Marco {
    destinos: Vec<Option<E>>,
    faltan: usize,
    valor: V,
    /// Elementos retirados: comparten destino con el siguiente (`_, _ = …`).
    repetidos: Vec<usize>,
}

pub struct Ej<'a> {
    pub codigos: &'a [Codigo],
    pub ver: u8,
    pub pila: Vec<V>,
    pub sal: Vec<St>,
    n: u32,
    marcos: Vec<Marco>,
    grupo: Vec<(E, V)>,
    /// Copias consumidas por expresiones: deben saldarse con una asignación aumentada.
    copias: i32,
    pub linea: u32,
    importados: Vec<(N, Option<N>)>,
    /// Desplazamiento en el que la pila estuvo por última vez en su nivel base.
    pub inicio: usize,
    base: usize,
    /// Rechaza cualquier sentencia: se busca una expresión pura.
    pub pura: bool,
    pub modo: Modo,
}

/// Particularidades del código que se ejecuta.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Modo {
    Normal,
    /// Función `__annotate__`: UNPACK_SEQUENCE 1 es una anotación con estrella.
    Anotaciones,
    /// Función de una comprensión: la primera colección vacía es el acumulador.
    Comprension,
}

pub type R<T> = Result<T, String>;

fn es_marca(e: &E) -> bool {
    matches!(&**e, Expr::Marca(_))
}

pub fn plana(v: &V) -> bool {
    !es_marca(&v.e)
}

impl<'a> Ej<'a> {
    pub fn nuevo(codigos: &'a [Codigo], ver: u8, pila: Vec<V>) -> Self {
        let n = pila.iter().map(|v| v.n).max().unwrap_or(0) + 1;
        let base = pila.len();
        Ej { codigos, ver, pila, sal: vec![], n, marcos: vec![], grupo: vec![], copias: 0, linea: 0, importados: vec![], inicio: 0, base, pura: false, modo: Modo::Normal }
    }

    pub fn mete(&mut self, e: E) {
        self.n += 1;
        self.pila.push(V { e, n: self.n, d: 0, cad: false, bucle: 0 });
    }
    fn mete_x(&mut self, x: Expr) {
        self.mete(e(x));
    }
    fn mete_m(&mut self, m: Marca) {
        self.mete(marca(m));
    }
    fn saca_v(&mut self) -> R<V> {
        self.pila.pop().ok_or_else(|| "pila vacía".into())
    }
    /// Retira un valor como expresión del programa.
    fn saca(&mut self) -> R<E> {
        let v = self.saca_v()?;
        if v.cad {
            return Err("comparación encadenada incompleta".into());
        }
        if v.d != 0 {
            self.copias += 1;
        }
        match &*v.e {
            Expr::Marca(m) => Err(format!("valor interno usado como expresión ({m:?})")),
            _ => Ok(v.e),
        }
    }
    fn saca_n(&mut self, n: u32) -> R<Vec<E>> {
        let n = n as usize;
        if n > self.pila.len() {
            return Err("pila insuficiente".into());
        }
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.saca()?);
        }
        v.reverse();
        Ok(v)
    }
    fn emite(&mut self, s: Sent) -> R<()> {
        if self.pura {
            return Err("sentencia en una expresión".into());
        }
        if self.copias != 0 {
            return Err("valor duplicado sin explicar".into());
        }
        if !self.grupo.is_empty() || self.pila.iter().any(plana) {
            return Err("sentencia dentro de una expresión".into());
        }
        self.sal.push(st(self.linea, s));
        self.linea = 0;
        Ok(())
    }

    pub fn acabado(&self) -> R<()> {
        if self.copias != 0 || !self.grupo.is_empty() || self.marcos.iter().any(|m| m.faltan > 0) || !self.importados.is_empty() {
            return Err("sentencia partida entre bloques".into());
        }
        Ok(())
    }

    fn definicion(&self, x: &E, destino: &E) -> Option<(Vec<E>, E, N)> {
        let Expr::Nombre(n) = &**destino else { return None };
        let mut decos = vec![];
        let mut y = x;
        loop {
            match &**y {
                Expr::Funcion(f) => {
                    let c = &self.codigos[f.codigo];
                    if c.nombre.starts_with('<') || !n.ends_with(&*c.nombre) {
                        return None;
                    }
                    return Some((decos, y.clone(), n.clone()));
                }
                Expr::Clase(_, m, _, _) => {
                    return n.ends_with(&**m).then(|| (decos, y.clone(), n.clone()));
                }
                Expr::Llamada(f, a) => {
                    if let Expr::Funcion(g) = &**f {
                        if self.codigos[g.codigo].nombre.starts_with("<generic parameters of ") {
                            return Some((decos, y.clone(), n.clone()));
                        }
                    }
                    match &a[..] {
                        [Arg::Pos(z)] => {
                            decos.push(f.clone());
                            y = z;
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
    }

    fn guarda(&mut self, t: E) -> R<()> {
        let v = self.saca_v()?;
        if matches!(&*t, Expr::Nombre(n) if &**n == ".generic_base") {
            return Ok(());
        }
        self.guarda_v(t, v)
    }

    fn guarda_v(&mut self, t: E, v: V) -> R<()> {
        if v.cad {
            return Err("comparación encadenada incompleta".into());
        }
        if v.d != 0 {
            let o = self.pila.iter_mut().rev().find(|x| x.n == v.d).ok_or("copia sin original")?;
            let nueva = match &*o.e {
                Expr::Asigna(ts, x) => {
                    let mut ts = ts.clone();
                    ts.push(t);
                    Expr::Asigna(ts, x.clone())
                }
                Expr::Marca(_) => return Err("copia de un valor interno".into()),
                _ => Expr::Asigna(vec![t], o.e.clone()),
            };
            o.e = e(nueva);
            return Ok(());
        }
        if let Expr::Marca(m) = &*v.e {
            match m {
                Marca::Hueco(k, i) => {
                    let m = &mut self.marcos[*k];
                    for j in std::mem::take(&mut m.repetidos) {
                        m.destinos[j] = Some(if m.destinos[j].is_some() { e(Expr::Estrella(t.clone())) } else { t.clone() });
                    }
                    let h = m.destinos.get_mut(*i as usize).ok_or("hueco inválido")?;
                    // Un destino con estrella ya está marcado con Estrella(…).
                    *h = Some(match h {
                        Some(_) => e(Expr::Estrella(t)),
                        None => t,
                    });
                    m.faltan -= 1;
                    if m.faltan == 0 {
                        let ts = m.destinos.iter().map(|x| x.clone().unwrap_or_else(|| marca(Marca::Null))).collect();
                        let v = m.valor.clone();
                        return self.guarda_v(e(Expr::Tupla(ts)), v);
                    }
                    return Ok(());
                }
                Marca::ElemFor => return self.emite(Sent::DestinoFor(t)),
                Marca::ValorWith => return self.emite(Sent::DestinoWith(t)),
                Marca::Exc(_) => return self.emite(Sent::NombreExc(t)),
                Marca::Guardado(_) => return Ok(()),
                Marca::DeModulo(n, de) => {
                    let Expr::Nombre(alias) = &*t else { return Err("importación a un destino extraño".into()) };
                    if *de {
                        self.importados.push((n.clone(), (alias != n).then(|| alias.clone())));
                        return Ok(());
                    }
                    let (n, alias) = (n.clone(), alias.clone());
                    return self.emite(Sent::Importa(n, Some(alias)));
                }
                Marca::Modulo(0, n, de, false) if de.is_empty() => {
                    let Expr::Nombre(alias) = &*t else { return Err("importación a un destino extraño".into()) };
                    let raiz = n.split('.').next().unwrap_or("");
                    let con = if **alias == *raiz {
                        None
                    } else if raiz.len() == n.len() {
                        Some(alias.clone())
                    } else {
                        return Err("importación con destino incoherente".into());
                    };
                    let n = n.clone();
                    return self.emite(Sent::Importa(n, con));
                }
                m => return Err(format!("se guarda un valor interno ({m:?})")),
            }
        }
        let pendientes = self.pila.iter().any(plana);
        if pendientes || !self.grupo.is_empty() {
            self.grupo.push((t, v));
            if !pendientes {
                let mut g = std::mem::take(&mut self.grupo);
                g.sort_by_key(|x| x.1.n);
                let (ts, vs): (Vec<E>, Vec<E>) = g.into_iter().map(|(t, v)| (t, v.e)).unzip();
                if vs.iter().any(|x| matches!(&**x, Expr::Bin(_, _, _, true))) {
                    return Err("asignación aumentada en grupo".into());
                }
                return self.emite(Sent::Asigna(vec![e(Expr::Tupla(ts))], e(Expr::Tupla(vs))));
            }
            return Ok(());
        }
        match &*v.e {
            Expr::Bin(op, a, b, true) => {
                self.copias -= match &*t {
                    Expr::Nombre(_) => 0,
                    Expr::Attr(..) => 1,
                    Expr::Sub(_, i) if matches!(&**i, Expr::Rebanada(..)) && self.copias == 3 => 3,
                    Expr::Sub(..) => 2,
                    _ => return Err("asignación aumentada a un destino extraño".into()),
                };
                if *a != t {
                    return Err("asignación aumentada con destino distinto".into());
                }
                self.emite(Sent::AsignaOp(*op, t.clone(), b.clone()))
            }
            Expr::Asigna(ts, x) => {
                let mut ts = ts.clone();
                ts.push(t);
                self.emite(Sent::Asigna(ts, x.clone()))
            }
            _ => match self.definicion(&v.e, &t) {
                Some((d, f, n)) => self.emite(Sent::Define(d, f, n)),
                None => self.emite(Sent::Asigna(vec![t], v.e)),
            },
        }
    }

    fn llama(&mut self, f: V, args: Vec<Arg>) -> R<()> {
        if f.d != 0 {
            self.copias += 1;
        }
        match &*f.e {
            Expr::Marca(Marca::SalidaWith(..)) => {
                // Los tres None de `__exit__(None, None, None)` pueden ser copias.
                self.copias = 0;
                self.mete_m(Marca::ResWith);
                Ok(())
            }
            Expr::Marca(m) => Err(format!("llamada a un valor interno ({m:?})")),
            Expr::ConstruyeClase => {
                let mut it = args.into_iter();
                let (Some(Arg::Pos(c)), Some(Arg::Pos(n))) = (it.next(), it.next()) else { return Err("clase sin cuerpo".into()) };
                let (Expr::Funcion(g), Expr::Const(Valor::Txt(n))) = (&*c, &*n) else { return Err("clase con cuerpo extraño".into()) };
                self.mete_x(Expr::Clase(g.codigo, n.clone(), it.collect(), vec![]));
                Ok(())
            }
            _ => {
                self.mete_x(Expr::Llamada(f.e, args));
                Ok(())
            }
        }
    }

    /// Argumento de llamada: admite el iterador que reciben las comprensiones.
    fn argumentos(&mut self, n: u32) -> R<Vec<E>> {
        let n = n as usize;
        if n > self.pila.len() {
            return Err("pila insuficiente".into());
        }
        let mut v = vec![];
        for _ in 0..n {
            v.push(self.argumento()?);
        }
        v.reverse();
        Ok(v)
    }
    fn argumento(&mut self) -> R<E> {
        if let Some(Expr::Marca(Marca::Iter(x, _))) = self.pila.last().map(|v| &*v.e) {
            let x = x.clone();
            self.pila.pop();
            return Ok(x);
        }
        self.saca()
    }

    fn cima_mut(&mut self, n: u32) -> R<&mut V> {
        let l = self.pila.len();
        l.checked_sub(n as usize).filter(|_| n > 0).and_then(|i| self.pila.get_mut(i)).ok_or_else(|| "pila insuficiente".into())
    }

    pub fn corre(&mut self, ins: &[Ins]) -> R<()> {
        for (i, x) in ins.iter().enumerate() {
            if self.pila.len() <= self.base && self.grupo.is_empty() {
                self.inicio = i;
            }
            if self.linea == 0 && x.op != Op::Pop {
                self.linea = x.linea();
            }
            self.paso(&x.op)?;
        }
        if self.pila.len() <= self.base {
            self.inicio = ins.len();
        }
        Ok(())
    }

    pub fn paso(&mut self, op: &Op) -> R<()> {
        use Expr as X;
        match op {
            Op::Nop | Op::SetupAnot | Op::PopBlock => {}
            Op::Const(c) => self.mete(c.clone()),
            Op::Valor(c) => self.mete(c.clone()),
            Op::Null => self.mete_m(Marca::Null),
            Op::Carga(_, n) => self.mete(nombre(n)),
            Op::CargaLocales => self.mete_x(X::Interno("locals", vec![])),
            Op::CargaDict(n) => {
                self.saca()?;
                self.mete(nombre(n));
            }
            Op::CargaLimpia(n) => self.mete_m(Marca::Guardado(n.clone())),
            Op::Guarda(_, n) => self.guarda(nombre(n))?,
            Op::Borra(_, n) => self.emite(Sent::Borra(vec![nombre(n)]))?,
            Op::Attr(n, metodo) => {
                let a = self.saca()?;
                self.mete_x(X::Attr(a, n.clone()));
                if *metodo {
                    self.mete_m(Marca::Null);
                }
            }
            Op::GuardaAttr(n) => {
                let a = self.saca()?;
                self.guarda(e(X::Attr(a, n.clone())))?;
            }
            Op::BorraAttr(n) => {
                let a = self.saca()?;
                self.emite(Sent::Borra(vec![e(X::Attr(a, n.clone()))]))?;
            }
            Op::Super(n, metodo, dos) => {
                let yo = self.saca()?;
                let cl = self.saca()?;
                let s = self.saca()?;
                let args = if *dos { vec![Arg::Pos(cl), Arg::Pos(yo)] } else { vec![] };
                self.mete_x(X::Attr(e(X::Llamada(s, args)), n.clone()));
                if *metodo {
                    self.mete_m(Marca::Null);
                }
            }
            Op::Pop => {
                let v = self.saca_v()?;
                if v.d != 0 {
                    return Ok(());
                }
                match &*v.e {
                    X::Marca(Marca::Modulo(niv, n, de, _)) => {
                        if !de.is_empty() {
                            let l = std::mem::take(&mut self.importados);
                            if l.len() != de.len() {
                                return Err("importación incompleta".into());
                            }
                            self.emite(Sent::ImportaDe(*niv, n.clone(), l))?;
                        }
                    }
                    X::Marca(Marca::Hueco(k, i)) => {
                        let m = &mut self.marcos[*k];
                        if m.faltan < 2 || *i as usize >= m.destinos.len() {
                            return Err("elemento desempaquetado sin destino".into());
                        }
                        m.faltan -= 1;
                        m.repetidos.push(*i as usize);
                    }
                    X::Marca(_) => {}
                    X::Asigna(ts, x) if !matches!(&*ts[0], X::Nombre(_)) || ts.len() > 1 => {
                        let _ = x;
                        return Err("asignación encadenada como expresión".into());
                    }
                    _ => self.emite(Sent::Expr(v.e))?,
                }
            }
            Op::Dup(n) => {
                let l = self.cima_mut(*n)?;
                let mut c = l.clone();
                c.d = if c.d != 0 { c.d } else { c.n };
                self.n += 1;
                c.n = self.n;
                self.pila.push(c);
            }
            Op::DupDos => {
                self.paso(&Op::Dup(2))?;
                self.paso(&Op::Dup(2))?;
            }
            Op::Swap(n) => {
                let l = self.pila.len();
                let k = l.checked_sub(*n as usize).filter(|_| *n > 0).ok_or("pila insuficiente")?;
                self.pila.swap(k, l - 1);
            }
            Op::Rot(n) => {
                let l = self.pila.len();
                let k = l.checked_sub(*n as usize).filter(|_| *n > 0).ok_or("pila insuficiente")?;
                self.pila[k..].rotate_right(1);
            }
            Op::Un(o) => {
                let a = self.saca()?;
                self.mete_x(X::Un(*o, a));
            }
            Op::Bin(o, sitio) => {
                let b = self.saca()?;
                let a = self.saca()?;
                self.mete_x(X::Bin(*o, a, b, *sitio));
            }
            Op::Cmp(o) => {
                let b = self.saca()?;
                let a = self.saca_v()?;
                if a.cad {
                    let X::Cmp(x, l) = &*a.e else { return Err("comparación encadenada extraña".into()) };
                    let mut l = l.clone();
                    l.push((*o, b));
                    self.mete_x(X::Cmp(x.clone(), l));
                } else {
                    self.pila.push(a);
                    let a = self.saca()?;
                    self.mete_x(X::Cmp(a, vec![(*o, b)]));
                }
            }
            Op::CadenaIni(_) => {
                self.paso_cadena(op)?;
            }
            Op::EsNone(neg) if self.pila.last().is_some_and(|v| v.cad) => {
                self.mete(constante(Valor::Nada));
                self.paso(&Op::Cmp(if *neg { OpCmp::NoEs } else { OpCmp::Es }))?;
            }
            Op::EsNone(neg) => {
                let a = self.saca()?;
                self.mete_x(X::Cmp(a, vec![(if *neg { OpCmp::NoEs } else { OpCmp::Es }, constante(Valor::Nada))]));
            }
            Op::Subscr => {
                let b = self.saca()?;
                let a = self.saca()?;
                self.mete_x(X::Sub(a, b));
            }
            Op::GuardaSub => {
                let i = self.saca()?;
                let a = self.saca()?;
                self.guarda(e(X::Sub(a, i)))?;
            }
            Op::BorraSub => {
                let i = self.saca()?;
                let a = self.saca()?;
                self.emite(Sent::Borra(vec![e(X::Sub(a, i))]))?;
            }
            Op::Rebanada(n) => {
                let v = self.saca_n(*n)?;
                self.mete(rebanada(&v)?);
            }
            Op::SubRebanada => {
                let v = self.saca_n(2)?;
                let a = self.saca()?;
                self.mete_x(X::Sub(a, rebanada(&v)?));
            }
            Op::GuardaRebanada => {
                let v = self.saca_n(2)?;
                let a = self.saca()?;
                self.guarda(e(X::Sub(a, rebanada(&v)?)))?;
            }
            Op::Tupla(n) => {
                let v = self.saca_n(*n)?;
                self.mete_x(X::Tupla(v));
            }
            Op::Lista(0) | Op::Conj(0) | Op::Mapa(0) if self.modo == Modo::Comprension && self.pila.is_empty() && self.sal.is_empty() => {
                self.mete_m(Marca::Acum(match op {
                    Op::Lista(_) => TipoComp::Lista,
                    Op::Conj(_) => TipoComp::Conjunto,
                    _ => TipoComp::Dicc,
                }));
            }
            Op::Lista(n) => {
                let v = self.saca_n(*n)?;
                self.mete_x(X::Lista(v));
            }
            Op::Conj(n) => {
                let v = self.saca_n(*n)?;
                self.mete_x(X::Conj(v));
            }
            Op::Mapa(n) => {
                let v = self.saca_n(n.checked_mul(2).ok_or("pila insuficiente")?)?;
                self.mete_x(X::Dicc(v.chunks_exact(2).map(|c| (Some(c[0].clone()), c[1].clone())).collect()));
            }
            Op::MapaClaves(n) => {
                let k = self.saca()?;
                let X::Const(Valor::Tupla(k)) = &*k else { return Err("claves de diccionario extrañas".into()) };
                let v = self.saca_n(*n)?;
                if v.len() != k.v.len() {
                    return Err("claves de diccionario incoherentes".into());
                }
                self.mete_x(X::Dicc(k.v.iter().zip(v).map(|(k, v)| (Some(constante(k.clone())), v)).collect()));
            }
            Op::Texto(n) => {
                let v = self.saca_n(*n)?;
                let t = v
                    .into_iter()
                    .map(|x| match &*x {
                        X::Formato(a, c, f) => Trozo::Valor(a.clone(), *c, f.clone(), None),
                        _ => Trozo::Texto(x),
                    })
                    .collect();
                self.mete_x(X::FTexto(t));
            }
            Op::ListaExt(n) | Op::ConjExt(n) => {
                let v = self.saca()?;
                let c = self.cima_mut(*n)?;
                let nuevo = match (&*c.e, &*v) {
                    (X::Lista(l), X::Const(Valor::Tupla(t))) if l.is_empty() && *n == 1 => X::Lista(t.v.iter().cloned().map(constante).collect()),
                    (X::Conj(l), X::Const(Valor::Congelado(t))) if l.is_empty() && *n == 1 => X::Conj(t.v.iter().cloned().map(constante).collect()),
                    (X::Lista(_) | X::Conj(_), _) if *n == 1 => {
                        if let X::Lista(l) | X::Conj(l) = Arc::make_mut(&mut c.e) {
                            l.push(e(X::Estrella(v)));
                        }
                        return Ok(());
                    }
                    _ => return Err("ampliación de un valor que no es lista".into()),
                };
                if *n != 1 {
                    return Err("ampliación a distancia".into());
                }
                c.e = e(nuevo);
            }
            Op::MapaExt(n) => {
                let v = self.saca()?;
                let c = self.cima_mut(*n)?;
                if *n != 1 {
                    return Err("ampliación a distancia".into());
                }
                let X::Dicc(l) = Arc::make_mut(&mut c.e) else { return Err("ampliación de un valor que no es diccionario".into()) };
                match &*v {
                    X::Dicc(m) if !l.is_empty() && !m.is_empty() => l.extend(m.iter().cloned()),
                    _ => l.push((None, v)),
                }
            }
            Op::Agrega(n) => {
                let v = self.saca()?;
                let c = self.cima_mut(*n)?;
                if *n == 1 {
                    if matches!(&*c.e, X::Nombre(n) if &**n == "__conditional_annotations__") {
                        c.e = e(X::Interno("ANOT_COND", vec![v]));
                        return Ok(());
                    }
                    match Arc::make_mut(&mut c.e) {
                        X::Lista(l) | X::Conj(l) => l.push(v),
                        _ => return Err("elemento añadido a un valor que no es lista".into()),
                    }
                } else {
                    self.agrega(*n, v, None)?;
                }
            }
            Op::MapaAgrega(n) => {
                let v = self.saca()?;
                let k = self.saca()?;
                let c = self.cima_mut(*n)?;
                if *n == 1 {
                    let X::Dicc(l) = Arc::make_mut(&mut c.e) else { return Err("par añadido a un valor que no es diccionario".into()) };
                    l.push((Some(k), v));
                } else {
                    self.agrega(*n, k, Some(v))?;
                }
            }
            Op::ListaATupla => {
                let a = self.saca()?;
                let X::Lista(l) = &*a else { return Err("conversión a tupla de un valor extraño".into()) };
                self.mete_x(X::Tupla(l.clone()));
            }
            Op::UneSec(t, _, n) => {
                let mut l = vec![];
                for x in self.saca_n(*n)? {
                    match &*x {
                        X::Tupla(v) if !v.is_empty() => l.extend(v.iter().cloned()),
                        X::Const(Valor::Tupla(v)) if !v.v.is_empty() => l.extend(v.v.iter().cloned().map(constante)),
                        _ => l.push(e(X::Estrella(x))),
                    }
                }
                self.mete_x(match t {
                    TipoComp::Lista => X::Lista(l),
                    TipoComp::Conjunto => X::Conj(l),
                    _ => X::Tupla(l),
                });
            }
            Op::UneMapa(n) => {
                let mut l = vec![];
                for x in self.saca_n(*n)? {
                    match &*x {
                        X::Dicc(m) if !m.is_empty() => l.extend(m.iter().cloned()),
                        _ => l.push((None, x)),
                    }
                }
                self.mete_x(X::Dicc(l));
            }
            Op::Desempaca(n) => {
                if *n > 100_000 {
                    return Err("desempaquetado desmesurado".into());
                }
                if self.modo == Modo::Anotaciones && *n == 1 {
                    let v = self.saca()?;
                    self.mete_x(X::Estrella(v));
                    return Ok(());
                }
                let v = self.saca_v()?;
                self.desempaca(v, *n, None)?;
            }
            Op::DesempacaEx(a, b) => {
                if a + b > 100_000 {
                    return Err("desempaquetado desmesurado".into());
                }
                let v = self.saca_v()?;
                self.desempaca(v, a + b + 1, Some(*a))?;
            }
            Op::LlamaSimple(n) => {
                let a = self.argumentos(*n)?;
                let f = self.saca_v()?;
                self.llama(f, a.into_iter().map(Arg::Pos).collect())?;
            }
            Op::Llama(n) => {
                let a = self.argumentos(*n)?;
                let (f, primero) = self.funcion()?;
                let v = primero.into_iter().chain(a).map(Arg::Pos).collect();
                self.llama(f, v)?;
            }
            Op::LlamaKw(n, simple) => {
                let k = self.saca()?;
                let X::Const(Valor::Tupla(k)) = &*k else { return Err("nombres de argumento extraños".into()) };
                let a = self.argumentos(*n)?;
                let (f, primero) = if *simple { (self.saca_v()?, None) } else { self.funcion()? };
                let mut v: Vec<Arg> = primero.into_iter().chain(a).map(Arg::Pos).collect();
                let ini = v.len().checked_sub(k.v.len()).ok_or("nombres de argumento incoherentes")?;
                for (x, k) in v[ini..].iter_mut().zip(&k.v) {
                    let (Arg::Pos(y), Some(k)) = (&*x, k.txt()) else { return Err("nombre de argumento extraño".into()) };
                    *x = Arg::Clave(k.clone(), y.clone());
                }
                self.llama(f, v)?;
            }
            Op::LlamaEx(claves, hueco) => {
                let k = if *claves {
                    let v = self.saca_v()?;
                    if matches!(&*v.e, X::Marca(Marca::Null)) {
                        None
                    } else {
                        self.pila.push(v);
                        Some(self.saca()?)
                    }
                } else {
                    None
                };
                let a = self.saca()?;
                let f = if *hueco {
                    let (f, p) = self.funcion()?;
                    if p.is_some() {
                        return Err("llamada extendida extraña".into());
                    }
                    f
                } else {
                    self.saca_v()?
                };
                let mut v = vec![];
                match &*a {
                    X::Tupla(l) if k.is_some() || l.len() > 15 || l.iter().any(|x| matches!(&**x, X::Estrella(_))) => {
                        for x in l {
                            v.push(match &**x {
                                X::Estrella(y) => Arg::Estrella(y.clone()),
                                _ => Arg::Pos(x.clone()),
                            });
                        }
                    }
                    X::Const(Valor::Tupla(l)) if k.is_some() || l.v.len() > 15 => v.extend(l.v.iter().cloned().map(|x| Arg::Pos(constante(x)))),
                    _ => v.push(Arg::Estrella(a.clone())),
                }
                if let Some(k) = k {
                    match &*k {
                        X::Dicc(l) => {
                            for (c, x) in l {
                                match c.as_deref() {
                                    Some(X::Const(Valor::Txt(n))) if identificador(n) => v.push(Arg::Clave(n.clone(), x.clone())),
                                    Some(_) => v.push(Arg::Doble(e(X::Dicc(vec![(c.clone(), x.clone())])))),
                                    None => v.push(Arg::Doble(x.clone())),
                                }
                            }
                        }
                        _ => v.push(Arg::Doble(k.clone())),
                    }
                }
                self.llama(f, v)?;
            }
            Op::HazFunc(fl, cual) => {
                if *cual {
                    self.saca()?;
                }
                let c = self.saca()?;
                let X::Const(Valor::Codigo(k)) = &*c else { return Err("función sin código".into()) };
                let mut f = Func { codigo: *k, defs: vec![], defs_clave: vec![], anot: None, tipos: vec![] };
                for b in [8, 4, 2, 1] {
                    if fl & b != 0 {
                        let v = self.saca()?;
                        pon_func(&mut f, b, &v)?;
                    }
                }
                self.mete_x(X::Funcion(Box::new(f)));
            }
            Op::PonFunc(b) => {
                let f = self.saca()?;
                let v = self.saca()?;
                let X::Funcion(f) = &*f else { return Err("atributo de función sin función".into()) };
                let mut f = f.clone();
                pon_func(&mut f, *b, &v)?;
                self.mete_x(X::Funcion(f));
            }
            Op::Formato(c, esp) => {
                let f = if *esp { Some(self.saca()?) } else { None };
                let a = self.saca()?;
                // 3.13+: la conversión llega en una instrucción aparte.
                match &*a {
                    X::Interno(k, v) if c.is_none() && k.len() == 1 => self.mete_x(X::Formato(v[0].clone(), k.chars().next(), f)),
                    _ => self.mete_x(X::Formato(a, *c, f)),
                }
            }
            Op::Convierte(c) => {
                let a = self.saca()?;
                let k = match c {
                    Some('s') => "s",
                    Some('r') => "r",
                    Some('a') => "a",
                    _ => return Err("conversión desconocida".into()),
                };
                self.mete_x(X::Interno(k, vec![a]));
            }
            Op::Interpol(c, esp) => {
                let f = if *esp { Some(self.saca()?) } else { None };
                let t = self.saca()?;
                let a = self.saca()?;
                let X::Const(Valor::Txt(t)) = &*t else { return Err("interpolación sin texto".into()) };
                self.mete_x(X::Interpol(a, *c, f, t.clone()));
            }
            Op::Plantilla => {
                let i = self.saca()?;
                let t = self.saca()?;
                let textos: Vec<E> = match &*t {
                    X::Tupla(v) => v.clone(),
                    X::Const(Valor::Tupla(v)) => v.v.iter().cloned().map(constante).collect(),
                    _ => return Err("plantilla extraña".into()),
                };
                let vals: Vec<E> = match &*i {
                    X::Tupla(v) => v.clone(),
                    X::Const(Valor::Tupla(v)) if v.v.is_empty() => vec![],
                    _ => return Err("plantilla extraña".into()),
                };
                if textos.len() != vals.len() + 1 {
                    return Err("plantilla incoherente".into());
                }
                let mut v = vec![];
                for (k, t) in textos.into_iter().enumerate() {
                    if !matches!(&*t, X::Const(Valor::Txt(s)) if s.is_empty()) {
                        v.push(Trozo::Texto(t));
                    }
                    if let Some(x) = vals.get(k) {
                        let X::Interpol(a, c, f, t) = &**x else { return Err("plantilla extraña".into()) };
                        v.push(Trozo::Valor(a.clone(), *c, f.clone(), Some(t.clone())));
                    }
                }
                self.mete_x(X::TTexto(v));
            }
            Op::Importa(n) => {
                let de = self.saca()?;
                let niv = self.saca()?;
                let X::Const(Valor::Ent(niv)) = &*niv else { return Err("nivel de importación extraño".into()) };
                let l = match &*de {
                    X::Const(Valor::Tupla(t)) => t.v.iter().map(|x| x.txt().cloned().ok_or("importación extraña")).collect::<Result<Vec<_>, _>>()?,
                    X::Const(Valor::Nada) => vec![],
                    _ => return Err("importación extraña".into()),
                };
                self.mete_m(Marca::Modulo(u32::try_from(*niv).map_err(|_| "nivel de importación extraño")?, n.clone(), l, false));
            }
            Op::ImportaDe(n) => {
                let v = self.pila.last().ok_or("pila vacía")?;
                let m = match &*v.e {
                    X::Marca(Marca::Modulo(_, _, de, _)) if !de.is_empty() => {
                        if de.get(self.importados.len()) != Some(n) {
                            return Err("orden de importación extraño".into());
                        }
                        Marca::DeModulo(n.clone(), true)
                    }
                    X::Marca(Marca::Modulo(0, m, _, _)) => {
                        // import a.b.c as d
                        let mut it = m.split('.');
                        it.next();
                        if it.next() != Some(n) {
                            return Err("importación con alias extraña".into());
                        }
                        Marca::DeModulo(m.clone(), false)
                    }
                    X::Marca(Marca::DeModulo(m, false)) if m.split('.').any(|x| x == &**n) => Marca::DeModulo(m.clone(), false),
                    _ => return Err("importación extraña".into()),
                };
                self.mete_m(m);
            }
            Op::ImportaTodo => {
                let v = self.saca_v()?;
                let X::Marca(Marca::Modulo(niv, n, _, _)) = &*v.e else { return Err("importación extraña".into()) };
                self.emite(Sent::ImportaTodo(*niv, n.clone()))?;
                // La forma intrínseca deja un None que se retira después.
                if self.ver >= 12 {
                    self.mete_m(Marca::Null);
                }
            }
            // 3.13 repite GET_ITER sobre el iterador de un generador.
            Op::GetIter if matches!(self.pila.last().map(|v| &*v.e), Some(X::Marca(Marca::Iter(_, false)))) => {}
            Op::GetIter | Op::GetAiter => {
                let a = self.saca()?;
                self.mete_m(Marca::Iter(a, *op == Op::GetAiter));
            }
            Op::Yield => {
                let a = self.saca()?;
                self.mete_x(X::Yield(Some(a)));
            }
            Op::GetAwait => {
                let v = self.saca_v()?;
                match &*v.e {
                    X::Marca(Marca::ValorWith | Marca::ResWith | Marca::Suprime) => self.pila.push(v),
                    _ => {
                        self.pila.push(v);
                        let a = self.saca()?;
                        self.mete_x(X::Await(a));
                    }
                }
            }
            Op::GetYieldIter => {
                let a = self.saca()?;
                self.mete_x(X::YieldDe(a));
            }
            Op::YieldFrom => {
                let c = self.saca()?;
                if *c != X::Const(Valor::Nada) {
                    return Err("yield from extraño".into());
                }
                match self.pila.last().map(|v| &*v.e) {
                    Some(X::Await(_) | X::YieldDe(_) | X::Marca(Marca::ValorWith | Marca::ResWith | Marca::Suprime)) => {}
                    _ => return Err("yield from extraño".into()),
                }
            }
            Op::ABool => {
                let a = self.saca()?;
                self.mete_x(X::Un(OpUn::No, e(X::Un(OpUn::No, a))));
            }
            Op::ExcCoincide | Op::EgCoincide => {
                let t = self.saca()?;
                if self.ver <= 10 {
                    self.saca_v()?;
                }
                if !matches!(self.pila.last().map(|v| &*v.e), Some(X::Marca(Marca::Exc(_)))) {
                    return Err("comparación de excepción fuera de un manejador".into());
                }
                self.mete_m(Marca::CoincideExc(t, *op == Op::EgCoincide));
            }
            Op::Ret if matches!(self.pila.last().map(|v| &*v.e), Some(X::Marca(Marca::Acum(_)))) => {
                self.pila.pop();
                self.emite(Sent::Return(None))?;
            }
            Op::Ret => {
                let v = self.saca()?;
                if let X::Asigna(ts, _) = &*v {
                    if ts.len() > 1 {
                        return Err("asignación encadenada como expresión".into());
                    }
                }
                self.emite(Sent::Return(Some(v)))?;
            }
            Op::Raise(n) => {
                let c = if *n > 1 { Some(self.saca()?) } else { None };
                let x = if *n > 0 { Some(self.saca()?) } else { None };
                self.emite(Sent::Raise(x, c))?;
            }
            Op::Reraise => {}
            Op::PopExcept => {
                // ≥3.11 retira la excepción previa; antes, los tres valores guardados.
                let n = if self.ver >= 11 { 1 } else { 3 };
                for _ in 0..n {
                    let i = self.pila.iter().rposition(|v| matches!(&*v.e, X::Marca(Marca::Exc(_)))).ok_or("POP_EXCEPT sin excepción")?;
                    self.pila.remove(i);
                }
            }
            Op::PopFinally(_) => {
                for _ in 0..6 {
                    if let Some(i) = self.pila.iter().rposition(|v| matches!(&*v.e, X::Marca(Marca::Exc(_)))) {
                        self.pila.remove(i);
                    }
                }
            }
            Op::AntesWith(asinc) => {
                let a = self.saca()?;
                self.mete_m(Marca::SalidaWith(a, *asinc));
                if self.ver >= 14 {
                    self.mete_m(Marca::Null);
                }
                self.mete_m(Marca::ValorWith);
            }
            Op::WithExcept => self.mete_m(Marca::Suprime),
            Op::PushExc => {
                // [exc] → [previa, exc]
                let v = self.saca_v()?;
                self.mete_m(Marca::Exc(1));
                self.pila.push(v);
            }
            Op::ConstruyeClase => self.mete_x(X::ConstruyeClase),
            Op::ErrAsercion => self.mete_x(X::ErrorAsercion),
            Op::Intr1(k) => {
                let a = self.saca()?;
                let n = match k {
                    7 => "TYPEVAR",
                    8 => "PARAMSPEC",
                    9 => "TYPEVARTUPLE",
                    10 => "GENERICA",
                    11 => "TYPEALIAS",
                    _ => return Err(format!("función intrínseca {k} no admitida")),
                };
                self.mete_x(X::Interno(n, vec![a]));
            }
            Op::Intr2(k) => {
                let b = self.saca()?;
                let a = self.saca()?;
                let n = match k {
                    2 => "TYPEVAR_COTA",
                    3 => "TYPEVAR_OPCIONES",
                    4 => "FUNCION_GENERICA",
                    5 => "TIPO_DEFECTO",
                    _ => return Err(format!("función intrínseca {k} no admitida")),
                };
                self.mete_x(X::Interno(n, vec![a, b]));
            }
            Op::ConBool(y, b, neg) => {
                let a = self.saca()?;
                let a = if *neg { niega(&a) } else { a };
                self.mete(une(*y, &a, b));
            }
            Op::Ternario(a, b, inv) => {
                let c = self.saca()?;
                self.mete_x(if *inv { X::Si(niega(&c), b.clone(), a.clone()) } else { X::Si(c, a.clone(), b.clone()) });
            }
            Op::Comp(c) => {
                let v = self.saca_v()?;
                let X::Marca(Marca::Iter(it, _)) = &*v.e else { return Err("comprensión sin iterador".into()) };
                let X::Comp(t, a, b, l) = &**c else { return Err("comprensión extraña".into()) };
                let mut l = l.clone();
                l[0].iter = it.clone();
                self.mete_x(X::Comp(*t, a.clone(), b.clone(), l));
            }
            Op::Anota => {
                let k = self.saca()?;
                let v = self.saca()?;
                self.emite(Sent::Agrega(k, Some(v)))?;
            }
            Op::Raro(n) => return Err(format!("instrucción {n} no admitida")),
            _ => return Err(format!("instrucción no admitida en este contexto ({op:?})")),
        }
        Ok(())
    }

    fn paso_cadena(&mut self, op: &Op) -> R<()> {
        let Op::CadenaIni(o) = op else { return Ok(()) };
        let b = self.saca()?;
        let a = self.saca_v()?;
        let (x, mut l) = if a.cad {
            let Expr::Cmp(x, l) = &*a.e else { return Err("comparación encadenada extraña".into()) };
            (x.clone(), l.clone())
        } else {
            self.pila.push(a);
            (self.saca()?, vec![])
        };
        l.push((*o, b));
        self.mete_x(Expr::Cmp(x, l));
        if let Some(v) = self.pila.last_mut() {
            v.cad = true;
        }
        Ok(())
    }

    fn agrega(&mut self, n: u32, a: E, b: Option<E>) -> R<()> {
        // El acumulador está bajo los iteradores.
        let i = self.pila.len() - n as usize;
        if !matches!(&*self.pila[i].e, Expr::Marca(Marca::Acum(_))) || !self.pila[i + 1..].iter().all(|x| matches!(&*x.e, Expr::Marca(Marca::Iter(..)))) {
            return Err("elemento añadido a distancia".into());
        }
        self.emite(Sent::Agrega(a, b))
    }

    /// Función y posible primer argumento según el convenio de dos huecos.
    fn funcion(&mut self) -> R<(V, Option<E>)> {
        let b = self.saca_v()?;
        let a = self.saca_v()?;
        let nulo = |v: &V| matches!(&*v.e, Expr::Marca(Marca::Null));
        if nulo(&b) {
            return Ok((a, None));
        }
        if nulo(&a) {
            return Ok((b, None));
        }
        self.pila.push(b);
        let x = self.argumento()?;
        Ok((a, Some(x)))
    }

    fn desempaca(&mut self, v: V, n: u32, estrella: Option<u32>) -> R<()> {
        let k = self.marcos.len();
        let mut destinos = vec![None; n as usize];
        if let Some(s) = estrella {
            destinos[s as usize] = Some(marca(Marca::Null));
        }
        self.marcos.push(Marco { destinos, faltan: n as usize, valor: v, repetidos: vec![] });
        if n == 0 {
            let v = self.marcos[k].valor.clone();
            return self.guarda_v(e(Expr::Tupla(vec![])), v);
        }
        for i in (0..n).rev() {
            self.mete_m(Marca::Hueco(k, i));
        }
        Ok(())
    }
}

fn rebanada(v: &[E]) -> R<E> {
    let f = |i: usize| v.get(i).filter(|x| ***x != Expr::Const(Valor::Nada)).cloned();
    match v.len() {
        // `x[a:b:None]` explícito no es distinguible y equivale a `x[a:b:]`.
        2 | 3 => Ok(e(Expr::Rebanada(f(0), f(1), if v.len() == 3 { Some(v[2].clone()) } else { None }))),
        _ => Err("rebanada extraña".into()),
    }
}

fn pon_func(f: &mut Func, b: u32, v: &E) -> R<()> {
    match (b, &**v) {
        (8, _) => {}
        (1 | 2, Expr::Nombre(n)) if n.starts_with('.') => {
            if b == 1 {
                f.defs = vec![v.clone()];
            } else {
                f.defs_clave = vec![(n.clone(), v.clone())];
            }
        }
        (1, Expr::Tupla(l)) => f.defs = l.clone(),
        (1, Expr::Const(Valor::Tupla(l))) => f.defs = l.v.iter().cloned().map(constante).collect(),
        (2, Expr::Dicc(l)) => {
            for (k, x) in l {
                let Some(Expr::Const(Valor::Txt(k))) = k.as_deref() else { return Err("valores por defecto extraños".into()) };
                f.defs_clave.push((k.clone(), x.clone()));
            }
        }
        (4, Expr::Dicc(l)) => {
            let mut p = vec![];
            for (k, x) in l {
                let Some(Expr::Const(Valor::Txt(k))) = k.as_deref() else { return Err("anotaciones extrañas".into()) };
                p.push((k.clone(), x.clone()));
            }
            f.anot = Some(Anot::Pares(p));
        }
        (4, Expr::Tupla(_) | Expr::Const(Valor::Tupla(_))) => {
            let l: Vec<E> = match &**v {
                Expr::Tupla(l) => l.clone(),
                Expr::Const(Valor::Tupla(l)) => l.v.iter().cloned().map(constante).collect(),
                _ => vec![],
            };
            let mut p = vec![];
            for c in l.chunks_exact(2) {
                let Expr::Const(Valor::Txt(k)) = &*c[0] else { return Err("anotaciones extrañas".into()) };
                p.push((k.clone(), c[1].clone()));
            }
            f.anot = Some(Anot::Pares(p));
        }
        (16, Expr::Funcion(g)) => f.anot = Some(Anot::Diferida(g.codigo)),
        _ => return Err("atributo de función desconocido".into()),
    }
    Ok(())
}

pub const RESERVADAS: [&str; 35] = [
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in",
    "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield",
];

pub fn identificador(n: &str) -> bool {
    let mut c = n.chars();
    c.next().is_some_and(|c| c == '_' || c.is_alphabetic()) && c.all(|c| c == '_' || c.is_alphanumeric()) && !RESERVADAS.contains(&n)
}
