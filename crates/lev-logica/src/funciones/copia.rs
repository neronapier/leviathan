//! Ejecución simbólica del árbol de C.
use super::*;

pub(super) type EstC = Est<String>;
/// Dónde continúa lo que sale de una lista de sentencias.
#[derive(Default)]
pub(super) struct Salidas {
    pub rompe: Vec<Option<EstC>>,
    pub continua: Vec<Option<EstC>>,
    pub etiquetas: FxHashMap<usize, Option<EstC>>,
    pub vistas: FxHashSet<usize>,
    pub fin: Option<EstC>,
}
// Las mismas reglas de conversión con las que se ejecuta el C.
pub(super) use lev_nucleo::c::{comun, literal, promueve};
pub(super) fn flotante(t: Ty) -> bool {
    matches!(t, Ty::F(_))
}
impl Mundo<'_> {
    pub(super) fn convierte(&mut self, v: Id, de: Ty, a: Ty) -> R<Id> {
        let w = a.bits();
        Ok(match (de, a) {
            (x, y) if x == y => v,
            (Ty::F(_), Ty::F(_)) => self.un(U::FConv, v, w),
            (Ty::F(_), _) => return Err("conversión de flotante a entero sin la ayuda del preludio".into()),
            (Ty::I(_), Ty::F(_)) => self.un(U::DeInt, v, w),
            (_, Ty::F(_)) => self.un(U::DeNat, v, w),
            (d, Ty::Bool) => {
                let cero = self.k(0, d.bits());
                let c = self.bin(B::Eq, v, cero);
                self.no(c)
            }
            (Ty::I(x), _) if x < w => self.un(U::Sext, v, w),
            _ => self.ajusta(v, w),
        })
    }
    pub(super) fn exp_a(&mut self, x: &E, e: &EstC, t: Ty) -> R<Id> {
        let (v, de) = self.exp(x, e)?;
        self.convierte(v, de, t)
    }
    pub(super) fn exp(&mut self, x: &E, e: &EstC) -> R<(Id, Ty)> {
        self.cabe()?;
        Ok(match x {
            E::Var(n, t) => match e.v.get(n) {
                Some((v, d)) => (*v, *d),
                None => return Err(format!("el C usa sin asignar una variable de {} bits", t.bits())),
            },
            E::Num(v, t) => {
                let (v, t) = literal(*v, *t);
                (self.k(v, t.bits()), t)
            }
            E::Cast(t, a) => (self.exp_a(a, e, *t)?, *t),
            E::Bits(t, a) => {
                // Son funciones del preludio: el argumento se convierte al tipo del parámetro.
                let de = match t { Ty::F(w) => Ty::N(*w), _ => Ty::F(if t.bits() == 32 { 32 } else { 64 }) };
                let v = self.exp_a(a, e, de)?;
                (v, if flotante(*t) { *t } else { Ty::N(de.bits()) })
            }
            E::Un(U::Not, Ty::Bool, a) => {
                let v = self.exp_a(a, e, Ty::Bool)?;
                (self.no(v), Ty::Bool)
            }
            E::Un(op @ (U::Not | U::Neg), _, a) => {
                let (v, t) = self.exp(a, e)?;
                let p = promueve(t);
                if flotante(p) {
                    return Err("cambio de signo de un flotante".into());
                }
                let v = self.convierte(v, t, p)?;
                (self.un(*op, v, p.bits()), p)
            }
            E::Un(U::Zext | U::Sext | U::Trunc | U::FConv | U::DeInt | U::DeNat, ..) => return Err("conversión que no se escribe en C".into()),
            E::Un(op, t, a) => {
                let de = match op {
                    U::Popcnt | U::Clz | U::Ctz | U::Bswap => Ty::N(t.bits()),
                    U::AInt | U::AIntRedondeo => match self.tipo_de(a, e)? {
                        // `truncar` recibe un double: ampliar un float no cambia el resultado.
                        Ty::F(32) => Ty::F(32),
                        _ => Ty::F(64),
                    },
                    _ => *t,
                };
                let v = self.exp_a(a, e, de)?;
                // El tipo que declara la ayuda del preludio, no el anotado.
                let da = match op {
                    U::Popcnt | U::Clz | U::Ctz | U::Bswap => Ty::N(t.bits()),
                    U::AInt | U::AIntRedondeo => Ty::I(t.bits()),
                    _ => *t,
                };
                (self.un(*op, v, t.bits()), da)
            }
            E::Bin(op @ (B::And | B::Or), Ty::Bool, a, b) => {
                let x = self.exp_a(a, e, Ty::Bool)?;
                let sigue = if *op == B::And { x } else { self.no(x) };
                let y = match self.con(e, sigue) {
                    Some(e2) => self.exp_a(b, &e2, Ty::Bool)?,
                    None => return Ok((x, Ty::Bool)),
                };
                (self.bin(*op, x, y), Ty::Bool)
            }
            // Entre condiciones, el texto es `==` o `!=`.
            E::Bin(op, Ty::Bool, a, b) => {
                let ((x, tx), (y, ty)) = (self.exp(a, e)?, self.exp(b, e)?);
                let c = comun(tx, ty);
                if flotante(c) {
                    return Err("comparación de flotantes anotada como condición".into());
                }
                let (x, y) = (self.convierte(x, tx, c)?, self.convierte(y, ty, c)?);
                let i = self.bin(B::Eq, x, y);
                match op {
                    B::Eq => (i, Ty::Bool),
                    B::Xor | B::Add | B::Sub => (self.no(i), Ty::Bool),
                    _ => return Err(format!("operación {op:?} entre condiciones")),
                }
            }
            E::Bin(op @ (B::MulHU | B::MulHS), t, a, b) => {
                if !matches!((op, t), (B::MulHU, Ty::N(_)) | (B::MulHS, Ty::I(_))) {
                    return Err("mitad alta de un producto con otro signo".into());
                }
                let (x, y) = (self.exp_a(a, e, *t)?, self.exp_a(b, e, *t)?);
                (self.bin(*op, x, y), *t)
            }
            E::Bin(op @ (B::Shl | B::Shr | B::Sar), _, a, b) => {
                let (x, tx) = match **a {
                    // Se escribe con su tipo delante.
                    E::Num(v, d) => (self.k(v, d.bits()), d),
                    _ => self.exp(a, e)?,
                };
                let (y, ty) = self.exp(b, e)?;
                let (p, q) = (promueve(tx), promueve(ty));
                if flotante(p) || flotante(q) {
                    return Err("desplazamiento de un flotante".into());
                }
                let (x, y) = (self.convierte(x, tx, p)?, self.convierte(y, ty, q)?);
                let kw = self.k(p.bits() as u64, q.bits());
                let c = self.bin(B::Ult, y, kw);
                self.pide(&e.guarda, c, "desplazamiento mayor que el ancho");
                let y = self.ajusta(y, p.bits());
                let real = match (op, p) { (B::Shl, _) => B::Shl, (_, Ty::I(_)) => B::Sar, _ => B::Shr };
                (self.bin(real, x, y), p)
            }
            E::Bin(op, _, a, b) => {
                let ((x, tx), (y, ty)) = (self.exp(a, e)?, self.exp(b, e)?);
                let c = comun(tx, ty);
                let (x, y) = (self.convierte(x, tx, c)?, self.convierte(y, ty, c)?);
                let real = match (op, c) {
                    (B::Eq | B::FEq, Ty::F(_)) => B::FEq,
                    (B::Ult | B::Slt | B::FLt, Ty::F(_)) => B::FLt,
                    (B::Eq, _) => B::Eq,
                    (B::Ult | B::Slt, Ty::I(_)) => B::Slt,
                    (B::Ult | B::Slt, _) => B::Ult,
                    (B::Add | B::Sub | B::Mul | B::And | B::Or | B::Xor, Ty::I(_) | Ty::N(_)) | (B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax | B::FDesord, Ty::F(_)) => *op,
                    _ => return Err(format!("operación {op:?} entre {tx:?} y {ty:?}")),
                };
                let t = if matches!(real, B::Eq | B::Ult | B::Slt | B::FEq | B::FLt | B::FDesord) { Ty::Bool } else { c };
                (self.bin(real, x, y), t)
            }
            E::Div { resto, a, b, .. } => {
                let ((x, tx), (y, ty)) = (self.exp(a, e)?, self.exp(b, e)?);
                let c = comun(tx, ty);
                if flotante(c) {
                    return Err("división entera de flotantes".into());
                }
                let (x, y, s, w) = (self.convierte(x, tx, c)?, self.convierte(y, ty, c)?, matches!(c, Ty::I(_)), c.bits());
                let hi = if s { let k = self.k(w as u64 - 1, w); self.bin(B::Sar, x, k) } else { self.k(0, w) };
                (self.division(e, hi, x, y, s, *resto)?, c)
            }
            E::DivLarga { resto, t, hi, lo, b } => {
                let s = matches!(t, Ty::I(_));
                let (h, l, d) = (self.exp_a(hi, e, *t)?, self.exp_a(lo, e, Ty::N(t.bits()))?, self.exp_a(b, e, *t)?);
                (self.division(e, h, l, d, s, *resto)?, *t)
            }
            E::Si(c, a, b) => {
                let c = self.exp_a(c, e, Ty::Bool)?;
                let nc = self.no(c);
                let (ea, eb) = (self.con(e, c), self.con(e, nc));
                match (ea, eb) {
                    (Some(ea), Some(eb)) => {
                        let ((x, tx), (y, ty)) = (self.exp(a, &ea)?, self.exp(b, &eb)?);
                        let t = comun(tx, ty);
                        let (x, y) = (self.convierte(x, tx, t)?, self.convierte(y, ty, t)?);
                        (self.si(c, x, y), t)
                    }
                    (ea, _) => {
                        // Solo se llega a una rama, pero el tipo sale de las dos.
                        let t = comun(self.tipo_de(a, e)?, self.tipo_de(b, e)?);
                        (if ea.is_some() { self.exp_a(a, e, t)? } else { self.exp_a(b, e, t)? }, t)
                    }
                }
            }
            E::Mem(t, d) => {
                let d = self.exp_a(d, e, Ty::N(64))?;
                (self.leer(COPIA, e, d, t.bits())?, *t)
            }
            // Campos, elementos y punteros son otra forma de escribir una suma.
            E::Campo { .. } | E::Indice { .. } | E::Apunta(..) => return self.exp(&x.bajar(), e),
            E::Entrada(_) => return Err("el C depende de dónde está la pila".into()),
            E::Marco(d) => {
                let base = self.marco.ok_or("el C usa la pila sin tener marco")?.0;
                let (rsp, k) = (self.g.reg(self.conv.sp), self.k((base + d) as u64, 64));
                (self.bin(B::Add, rsp, k), Ty::N(64))
            }
            E::Dato(d, _) => (self.k(*d, 64), Ty::N(64)),
            E::Rotl(t, a, n) => {
                let w = t.bits();
                let (x, n) = (self.exp_a(a, e, Ty::N(w))?, self.exp_a(n, e, Ty::N(64))?);
                let m = self.k(w as u64 - 1, 64);
                let n = self.bin(B::And, n, m);
                let neg = self.un(U::Neg, n, 64);
                let r = self.bin(B::And, neg, m);
                let (n, r) = (self.ajusta(n, w), self.ajusta(r, w));
                let (i, d) = (self.bin(B::Shl, x, n), self.bin(B::Shr, x, r));
                (self.bin(B::Or, i, d), Ty::N(w))
            }
            E::Fma(..) | E::X87(..) => return Err("operación de coma flotante que aún no se trata".into()),
        })
    }
    /// Tipo con el que el texto declara una variable: es el que manda, diga lo que diga la asignación.
    pub(super) fn declarada(&self, n: &str) -> R<Ty> {
        self.decl.get(n).copied().ok_or_else(|| "usa una variable sin declarar".into())
    }
    /// Tipo de C de una expresión, sin que evaluarla deje rastro.
    pub(super) fn tipo_de(&mut self, x: &E, e: &EstC) -> R<Ty> {
        let l = (self.lado[COPIA].lect.len(), self.lado[COPIA].divs.len(), self.pedidas.len());
        let t = self.exp(x, e)?.1;
        self.lado[COPIA].lect.truncate(l.0);
        self.lado[COPIA].divs.truncate(l.1);
        self.pedidas.truncate(l.2);
        Ok(t)
    }
    /// Condición para que una división no falle. De una larga con signo, solo que el divisor no sea cero.
    pub(super) fn no_falla(&mut self, hi: Id, lo: Id, d: Id, s: bool) -> Id {
        let w = self.g.w(d);
        if !s {
            return self.bin(B::Ult, hi, d);
        }
        let (cero, kw) = (self.k(0, w), self.k(w as u64 - 1, w));
        let z = self.bin(B::Eq, d, cero);
        let o = if hi == self.bin(B::Sar, lo, kw) {
            let (min, menos) = (self.k(1 << (w - 1), w), self.k(u64::MAX, w));
            let (a, b) = (self.bin(B::Eq, lo, min), self.bin(B::Eq, d, menos));
            let o = self.bin(B::And, a, b);
            self.bin(B::Or, o, z)
        } else { z };
        self.no(o)
    }
    pub(super) fn division(&mut self, e: &EstC, hi: Id, lo: Id, d: Id, s: bool, resto: bool) -> R<Id> {
        // Si el original hizo esta misma división, basta con que la hiciera en este caso.
        let igual = self.lado[ORIG].divs.iter().find(|x| x.0 == (hi, lo, d, s) && x.2.is_subset(&e.suc)).cloned();
        if let Some((_, g, _, q, r)) = igual {
            let c = self.todas(g);
            self.pide(&e.guarda, c, "división que el original no hace");
            return Ok(if resto { r } else { q });
        }
        let w = self.g.w(d);
        let kw = self.k(w as u64 - 1, w);
        if s && hi != self.bin(B::Sar, lo, kw) {
            return Err("división larga con signo que el original no hace igual".into());
        }
        let c = self.no_falla(hi, lo, d, s);
        self.pide(&e.guarda, c, "división que puede fallar");
        // Lo pedido se demuestra aparte; aquí se evita suponerlo sin más.
        let mut g = e.guarda.clone();
        if self.g.constante(c).is_none() {
            g.insert(c);
        }
        let (q, r) = self.dividir(COPIA, &g, &e.suc, hi, lo, d, s);
        Ok(if resto { r } else { q })
    }
    pub(super) fn lista(&mut self, v: &[S], mut e: Option<EstC>, f: &FuncionC, sal: &mut Salidas) -> R<Option<EstC>> {
        for s in v {
            if let S::Etiqueta(l) = s {
                let otros = sal.etiquetas.remove(l).flatten();
                e = self.junta(e, otros);
                sal.vistas.insert(*l);
                continue;
            }
            // Lo que no se alcanza no se ejecuta, pero puede tener dentro etiquetas a las que se llega.
            let Some(mut x) = e.take() else {
                if contiene_etiqueta(s) {
                    return Err("salto al interior de un bloque".into());
                }
                continue;
            };
            e = match s {
                S::Asigna(n, _, a, _) => {
                    let t = self.declarada(n)?;
                    let v = self.exp_a(a, &x, t)?;
                    x.v.insert(n.clone(), (v, t));
                    Some(x)
                }
                S::Guarda(t, d, a, _) => {
                    let (d, v) = (self.exp_a(d, &x, Ty::N(64))?, self.exp_a(a, &x, *t)?);
                    self.escribir(COPIA, &mut x, d, v)?;
                    Some(x)
                }
                S::Si(c, a, b) => {
                    let c = self.exp_a(c, &x, Ty::Bool)?;
                    let nc = self.no(c);
                    let (ea, eb) = (self.con(&x, c), self.con(&x, nc));
                    let ea = self.lista(a, ea, f, sal)?;
                    let eb = self.lista(b, eb, f, sal)?;
                    self.junta(ea, eb)
                }
                S::Conmuta(a, casos, otro) => {
                    let (v, t) = self.exp(a, &x)?;
                    let p = promueve(t);
                    let (v, w) = (self.convierte(v, t, p)?, lev_nucleo::c::tipo_caso(a));
                    sal.rompe.push(None);
                    let (mut resto, mut cae) = (Some(x), None);
                    for (ks, cuerpo) in casos {
                        let mut entra = None;
                        for k in ks {
                            let Some(r) = resto.take() else { break };
                            let (k, tk) = literal(*k, w);
                            let k = self.k(k, tk.bits());
                            let k = self.convierte(k, tk, p)?;
                            let c = self.bin(B::Eq, v, k);
                            let nc = self.no(c);
                            let si = self.con(&r, c);
                            entra = self.junta(entra, si);
                            resto = self.con(&r, nc);
                        }
                        let entra = self.junta(cae, entra);
                        cae = self.lista(cuerpo, entra, f, sal)?;
                    }
                    let entra = self.junta(cae, resto);
                    let fin = self.lista(otro, entra, f, sal)?;
                    let rotos = sal.rompe.pop().flatten();
                    self.junta(fin, rotos)
                }
                S::Rompe => {
                    let previo = sal.rompe.pop().ok_or("break fuera de lugar")?;
                    let j = self.junta(previo, Some(x));
                    sal.rompe.push(j);
                    None
                }
                S::Ve(l) => {
                    if sal.vistas.contains(l) {
                        return Err("tiene un bucle hecho con goto".into());
                    }
                    let previo = sal.etiquetas.remove(l).flatten();
                    let j = self.junta(previo, Some(x));
                    sal.etiquetas.insert(*l, j);
                    None
                }
                S::Retorna(a) => {
                    if let Some(a) = a {
                        let t = f.ret.ok_or("devuelve un valor sin declararlo")?;
                        let v = self.exp_a(a, &x, t)?;
                        x.v.insert(RET.into(), (v, t));
                    }
                    self.retorna(x, sal);
                    None
                }
                S::RetornaVarios(_) => return Err("devuelve varios resultados".into()),
                S::RetornaPar(a, b) => {
                    let (p, q) = (self.exp_a(a, &x, Ty::N(64))?, self.exp_a(b, &x, Ty::N(64))?);
                    x.v.insert(RET.into(), (p, Ty::N(64)));
                    x.v.insert(RET2.into(), (q, Ty::N(64)));
                    self.retorna(x, sal);
                    None
                }
                S::Trampa => {
                    self.lado[COPIA].trampas.push(x.guarda);
                    None
                }
                S::Continua => {
                    let previo = sal.continua.pop().ok_or("continue fuera de lugar")?;
                    let j = self.junta(previo, Some(x));
                    sal.continua.push(j);
                    None
                }
                S::Mientras(c, b) => self.bucle(x, Some(c), b, None, None, f, sal)?,
                S::Hasta(b, c) => self.bucle(x, None, b, None, Some(c), f, sal)?,
                S::Bucle(b) => self.bucle(x, None, b, None, None, f, sal)?,
                S::Para(ini, c, paso, b) => {
                    let x = self.lista(std::slice::from_ref(&**ini), Some(x), f, sal)?.ok_or("inicio de bucle que no acaba")?;
                    self.bucle(x, Some(c), b, Some(paso), None, f, sal)?
                }
                S::Llama { r, r2, a, args, dir, .. } => self.llama_c(x, *dir, a, args, r.as_ref(), r2.as_ref())?,
                S::Etiqueta(_) => None,
            };
        }
        Ok(e)
    }
    // ---- Llamadas ----

    /// La llamada del original que sale de la misma instrucción debe ser la misma. Devuelve el estado al volver.
    fn llama_c(&mut self, mut x: EstC, ins: u64, a: &Dest, args: &[E], r: Option<&(String, Ty)>, r2: Option<&String>) -> R<Option<EstC>> {
        let vals = args.iter().map(|a| self.exp(a, &x)).collect::<R<Vec<_>>>()?;
        let destino = match a {
            Dest::Func(d, _) => self.k(*d, 64),
            Dest::Ranura(d, _) => {
                let d = Dir { base: vec![], off: *d };
                self.valor(COPIA, &x.mem, &x.guarda, &d, 8)?
            }
            Dest::Puntero(p) => self.exp_a(p, &x, Ty::N(64))?,
        };
        let p = self.pistas.get(&ins).ok_or("llamada sin instrucción")?;
        let libre = lev_nucleo::c::sin_prototipo(a, r, r2, p.ret);
        let Some(&s) = self.llamadas.get(&ins) else {
            let nunca = self.k(0, 1);
            self.pide(&x.guarda, nunca, "el C hace una llamada que el original no hace");
            return Ok(None);
        };
        let l = self.suc[s].llamada.clone().ok_or("el suceso no es una llamada")?;
        let (marco, muerto, mem) = (self.suc[s].marco, self.suc[s].muerto, self.suc[s].mem.clone());
        self.igual(&x.guarda, l.destino, destino, "llaman a funciones distintas");
        // Los dos lados llegan aquí a la vez (se demuestra aparte), así que valen las condiciones de ambos.
        let en: Guarda = x.guarda.union(&self.suc[s].guarda).copied().collect();
        for (k, ((lugar, w), (v, t))) in p.args.iter().zip(&vals).enumerate() {
            if *w == 0 {
                continue;
            }
            let o = match *lugar {
                Lugar::Entero(n) => { let r = *self.conv.enteros.get(n as usize).ok_or("argumento sin registro")?; l.regs.get(&r).map_or_else(|| self.g.reg(r), |x| x.0) }
                Lugar::Flotante(n) => { let r = *self.conv.flotantes.get(n as usize).ok_or("argumento sin registro")?; l.regs.get(&r).map_or_else(|| self.g.reg(r), |x| x.0) }
                Lugar::Pila(d) => {
                    let d = Dir { base: vec![(self.g.reg(self.conv.sp), 1)], off: (l.sp + d) as u64 };
                    self.valor(ORIG, &mem, &en, &d, 8)?
                }
            };
            // Sin firma no se sabe cuántos bits mira: solo se admite pasar menos si los demás no dicen nada.
            if k >= p.fijos && !flotante(*t) && *w < 64 && !matches!(lugar, Lugar::Pila(_)) && self.anchura(o, 12) > *w && !self.con_signo(o, *w, 12) && self.toca_pila(o) & BASURA == 0 {
                return Err("pasa menos bits de los que hay a una función sin firma".into());
            }
            // Lo que no tiene parámetro va según el tipo que ve C, que ha de ser con el que se colocó.
            if k >= p.fijos && (flotante(*t), t.bits() == 64) != p.vistos[k - p.fijos] {
                return Err("un argumento sin parámetro no tiene el tipo anotado".into());
            }
            // Una función variádica se declara sin parámetros: cada valor va al banco de su clase.
            if k < p.fijos && p.firma.as_ref().is_some_and(|f| f.variadica) && !matches!(lugar, Lugar::Pila(_)) && flotante(*t) != matches!(lugar, Lugar::Flotante(_)) {
                return Err("un argumento de una función variádica va en un registro de otra clase".into());
            }
            // Si se recoge otra cosa que lo declarado, la llamada va sin prototipo y nada convierte sus argumentos.
            if libre && k < p.fijos && (flotante(*t) != matches!(lugar, Lugar::Flotante(_)) && !matches!(lugar, Lugar::Pila(_)) || t.bits().max(if flotante(*t) { 0 } else { 32 }) < *w) {
                return Err("un argumento va sin convertir a una función llamada sin prototipo".into());
            }
            let como = if matches!(lugar, Lugar::Flotante(_)) || flotante(*t) && k >= p.fijos { Ty::F(*w) } else { Ty::N(*w) };
            let v = self.convierte(*v, *t, como)?;
            let o = self.ajusta(o, *w);
            self.igual(&en, o, v, "pasan argumentos distintos");
            self.escapa(v)?;
        }
        if p.firma.as_ref().is_none_or(|f| f.variadica) {
            self.sobran(p, &l, &mem, &en)?;
        }
        self.compara([&mem, &x.mem], &en, marco, muerto, "llaman con memoria distinta")?;
        self.suc[s].copias.push((x.guarda.clone(), self.orden_c));
        self.orden_c += 1;
        self.pon_capa(COPIA, &mut x, s);
        if p.firma.as_ref().is_some_and(|f| f.no_vuelve) {
            return Ok(None);
        }
        if let Some(n) = r2 {
            if p.ret != Ret::Par {
                return Err("recoge una segunda mitad que la firma no da".into());
            }
            let t = self.declarada(n)?;
            let v = self.convierte(l.seg, Ty::N(64), t)?;
            x.v.insert(n.clone(), (v, t));
        }
        if let Some((n, t)) = r {
            if self.declarada(n)? != *t {
                return Err("recoge un resultado en una variable de otro tipo".into());
            }
            let v = match (p.ret, t) {
                (Ret::Flotante(w), Ty::F(z)) if w == *z => l.flot,
                (Ret::Desconocido, Ty::F(z)) if *z == 64 || matches!(a, Dest::Puntero(_)) => l.flot,
                (Ret::Entero(w), Ty::I(z) | Ty::N(z)) if *z <= w => l.ent,
                (Ret::Par | Ret::Desconocido, Ty::I(_) | Ty::N(_)) => l.ent,
                _ => return Err("recoge un resultado que no es el de la firma".into()),
            };
            let v = self.ajusta(v, t.bits());
            x.v.insert(n.clone(), (v, *t));
        }
        Ok(Some(x))
    }
    /// En una llamada sin firma, ningún argumento que el original pudiera estar pasando debe faltar en el C.
    fn sobran(&mut self, p: &Pista, l: &Llamada, mem: &[usize], en: &Guarda) -> R<()> {
        let usa = |x: Lugar| p.args.iter().any(|a| a.0 == x);
        let conv = self.conv;
        let mut nf = 0;
        let vect = if conv.al && p.firma.is_some() {
            // AL dice cuántos registros vectoriales lleva: con eso basta.
            nf = p.args.iter().filter(|a| matches!(a.0, Lugar::Flotante(_))).count() as u64;
            let (a, b) = (l.regs.get(&conv.ent).map_or_else(|| self.g.reg(conv.ent), |x| x.0), self.k(nf, 8));
            let a = self.ajusta(a, 8);
            self.igual(en, a, b, "llevan otro número de argumentos de coma flotante");
            &[][..]
        } else { conv.flotantes };
        let ent = conv.enteros[..conv.fijos].iter().enumerate().map(|(k, r)| (Lugar::Entero(k as u8), *r));
        let lista: Vec<(Lugar, Reg)> = ent.chain(vect.iter().enumerate().map(|(k, r)| (Lugar::Flotante(k as u8), *r))).collect();
        for (x, r) in lista {
            let Some((v, _)) = l.regs.get(&r).copied().filter(|_| !usa(x)) else {
                if !usa(x) && self.propios.tiene(r) {
                    return Err("quizá pasa más argumentos a una función sin firma".into());
                }
                continue;
            };
            let intacto = v == self.g.reg(r) && !self.propios.tiene(r);
            if !intacto && self.toca_pila(v) & BASURA == 0 {
                return Err("quizá pasa más argumentos a una función sin firma".into());
            }
        }
        let _ = nf;
        // Con los registros llenos, los siguientes irían en la pila.
        let llenos = (0..conv.fijos).all(|k| usa(Lugar::Entero(k as u8)));
        let sig = p.args.iter().filter_map(|a| if let Lugar::Pila(d) = a.0 { Some(d + conv.hueco) } else { None }).max().unwrap_or(conv.pila0);
        if llenos && mem.iter().any(|k| {
            let x = &self.lado[ORIG].escr[*k];
            x.capa.is_none() && x.dir.base == [(self.g.reg(conv.sp), 1)] && x.dir.off as i64 <= l.sp + sig && l.sp + sig < x.dir.off as i64 + x.bytes as i64
        }) {
            return Err("quizá pasa más argumentos a una función sin firma".into());
        }
        Ok(())
    }

    // ---- Bucles ----

    /// `while (antes) cuerpo`, `do cuerpo while (despues)` o `while (true) cuerpo`.
    fn bucle(&mut self, mut x: EstC, antes: Option<&E>, cuerpo: &[S], paso: Option<&S>, despues: Option<&E>, f: &FuncionC, sal: &mut Salidas) -> R<Option<EstC>> {
        let h = *self.parejas.get(self.lazo_c).ok_or("bucle sin pareja")?;
        self.lazo_c += 1;
        // Aunque al original no se llegue, los bucles de dentro tienen su número.
        let Some(l) = self.lazos.get(&h) else {
            let nunca = self.k(0, 1);
            self.pide(&x.guarda, nunca, "el C entra en un bucle en el que el original no entra");
            self.lazo_c += cuerpo.iter().map(cuenta_bucles).sum::<usize>();
            return Ok(None);
        };
        let s = l.suceso;
        if !self.suc[s].copias.is_empty() {
            return Err("un bucle aparece dos veces en el C".into());
        }
        let en: Guarda = x.guarda.union(&self.suc[s].guarda).copied().collect();
        let (ajena, marco, muerto, mem) = { let s = &self.suc[s]; (s.ajena, s.marco, s.muerto, s.mem.clone()) };
        if ajena || marco {
            self.compara([&mem, &x.mem], &en, marco, muerto, "llegan a un bucle con memoria distinta")?;
        }
        self.suc[s].copias.push((x.guarda.clone(), self.orden_c));
        self.orden_c += 1;
        self.pon_capa(COPIA, &mut x, s);
        // Lo que el cuerpo asigna pasa a valer lo que su pareja del original.
        let mut asignadas = BTreeSet::new();
        cuerpo.iter().chain(paso).for_each(|s| asigna(s, &mut asignadas));
        let mut vars = vec![];
        for n in asignadas {
            // La que no tiene valor al llegar se asigna dentro antes de usarse, o el C no se admite.
            let Some((v, t)) = x.v.get(&n).copied() else { continue };
            let (nuevo, sitio) = match self.elige(h, &n, v)? {
                Some((sitio, v)) => (v, Some(sitio)),
                None => {
                    let y = self.g.tmp(t.bits()).1;
                    self.pila.insert(y, BASURA | PILA);
                    (y, None)
                }
            };
            x.v.insert(n.clone(), (nuevo, t));
            vars.push((n, t, sitio));
        }
        if let Some(l) = self.lazos.get_mut(&h) { l.vars = vars }
        self.dentro.push(h);
        let mut fuera = None;
        let mut e = Some(x);
        if let Some(c) = antes {
            let x = e.take().ok_or("bucle sin estado")?;
            let c = self.exp_a(c, &x, Ty::Bool)?;
            let nc = self.no(c);
            fuera = self.con(&x, nc);
            e = self.con(&x, c);
        }
        sal.rompe.push(None);
        sal.continua.push(None);
        let fin = self.lista(cuerpo, e, f, sal)?;
        let sigue = sal.continua.pop().flatten();
        let mut vuelta = self.junta(fin, sigue);
        if let Some(p) = paso { vuelta = self.lista(std::slice::from_ref(p), vuelta, f, sal)? }
        if let (Some(c), Some(x)) = (despues, vuelta.clone()) {
            let c = self.exp_a(c, &x, Ty::Bool)?;
            let nc = self.no(c);
            fuera = self.con(&x, nc);
            vuelta = self.con(&x, c);
        }
        self.dentro.pop();
        if let Some(l) = self.lazos.get_mut(&h) { l.vuelta_c = vuelta }
        let rotos = sal.rompe.pop().flatten();
        Ok(self.junta(fuera, rotos))
    }
    /// Busca un sitio del original que al llegar al bucle valga lo mismo que una variable del C, y devuelve lo que
    /// vale en la cabeza.
    fn elige(&mut self, h: Destino, n: &str, v: Id) -> R<Option<(Sitio, Id)>> {
        let (w, l) = (self.g.w(v), &self.lazos[&h]);
        let (sitios, vuelta) = (l.sitios.clone(), l.vuelta.clone());
        let mut cand: Vec<(bool, Sitio, Id)> = vec![];
        let mut vistos = FxHashSet::default();
        for (s, nuevo, antes) in sitios {
            if self.ajusta(antes, w) != v && !self.amplia(antes, v) {
                continue;
            }
            // De los que valen siempre lo mismo basta uno.
            if vistos.insert(nuevo) {
                let vacio = match &vuelta { Some(e) => { let x = self.en_sitio(e, s)?; self.toca_pila(x) & BASURA != 0 } None => false };
                cand.push((vacio, s, nuevo));
            }
        }
        cand.sort_by_key(|c| (c.0, c.1));
        let p = self.hip.vars.entry((h, n.to_string())).or_default();
        if let Some(c) = cand.iter().find(|c| Some(c.1) == p.actual) {
            let v = c.2;
            let s = c.1;
            return Ok(Some((s, self.ajusta(v, w))));
        }
        if cand.iter().all(|c| p.probadas.contains(&c.1)) && !cand.is_empty() && p.vueltas < 2 {
            p.probadas.clear();
            p.vueltas += 1;
        }
        let c = cand.into_iter().find(|c| !p.probadas.contains(&c.1));
        p.actual = c.as_ref().map(|c| c.1);
        Ok(match c {
            Some((_, s, v)) => Some((s, self.ajusta(v, w))),
            None => None,
        })
    }
    /// ¿Es `v` un valor más ancho que el sitio, con el resto a cero?
    fn amplia(&mut self, antes: Id, v: Id) -> bool {
        self.g.w(antes) < self.g.w(v) && { let x = self.ajusta(antes, self.g.w(v)); x == v }
    }
    /// Comprueba que cada variable sigue emparejada tras una vuelta; si no, se prueba con otro sitio.
    pub(super) fn ajusta_vars(&mut self) -> R<()> {
        for h in self.lazos.keys().copied().collect::<Vec<_>>() {
            let l = &self.lazos[&h];
            let (Some(o), Some(c)) = (l.vuelta.clone(), l.vuelta_c.clone()) else { continue };
            let (vars, sitios) = (l.vars.clone(), l.sitios.clone());
            let en: Guarda = o.guarda.union(&c.guarda).copied().collect();
            let k = self.todas(en.iter().copied());
            for (n, t, s) in vars {
                let Some(s) = s else { continue };
                let v = c.v.get(&n).ok_or("una variable del bucle queda sin valor")?.0;
                let x = self.en_sitio(&o, s)?;
                let x = self.ajusta(x, t.bits());
                if x == v || matches!(demostrar_hasta(&self.g, x, v, &[k], &self.efectos, 60, &mut self.queda), Ok(Veredicto::Demostrado)) {
                    continue;
                }
                // Quizá otro sitio cuadra a la primera.
                let mut otro = None;
                for (z, ..) in &sitios {
                    let y = self.en_sitio(&o, *z)?;
                    if self.g.w(y) >= t.bits() && self.ajusta(y, t.bits()) == v && *z != s {
                        otro = Some(*z);
                        break;
                    }
                }
                let p = self.hip.vars.entry((h, n)).or_default();
                p.probadas.insert(s);
                p.actual = otro.filter(|z| !p.probadas.contains(z));
                self.rehacer = true;
            }
        }
        Ok(())
    }
    pub(super) fn retorna(&mut self, mut x: EstC, sal: &mut Salidas) {
        // Las variables ya no hacen falta.
        x.v.retain(|n, _| n == RET || n == RET2);
        let previo = sal.fin.take();
        sal.fin = self.junta(previo, Some(x));
    }
}
pub(super) const RET: &str = "\0devuelve";
pub(super) const RET2: &str = "\0devuelve2";

pub(super) fn contiene_etiqueta(s: &S) -> bool {
    match s {
        S::Etiqueta(_) => true,
        S::Si(_, a, b) => a.iter().chain(b).any(contiene_etiqueta),
        S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) | S::Para(_, _, _, a) => a.iter().any(contiene_etiqueta),
        S::Conmuta(_, c, d) => c.iter().flat_map(|c| &c.1).chain(d).any(contiene_etiqueta),
        _ => false,
    }
}
/// Sentencias que contiene otra.
pub(super) fn partes(s: &S) -> Vec<&S> {
    match s {
        S::Si(_, a, b) => a.iter().chain(b).collect(),
        S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) => a.iter().collect(),
        S::Para(i, _, p, a) => [&**i, &**p].into_iter().chain(a).collect(),
        S::Conmuta(_, c, d) => c.iter().flat_map(|c| &c.1).chain(d).collect(),
        _ => vec![],
    }
}
pub(super) fn cuenta_trampas(s: &S) -> usize {
    matches!(s, S::Trampa) as usize + partes(s).into_iter().map(cuenta_trampas).sum::<usize>()
}
fn cuenta_bucles(s: &S) -> usize {
    matches!(s, S::Mientras(..) | S::Hasta(..) | S::Bucle(..) | S::Para(..)) as usize + partes(s).into_iter().map(cuenta_bucles).sum::<usize>()
}
fn asigna(s: &S, v: &mut BTreeSet<String>) {
    match s {
        S::Asigna(n, ..) => { v.insert(n.clone()); }
        S::Llama { r, r2, .. } => v.extend(r.iter().map(|r| r.0.clone()).chain(r2.iter().cloned())),
        _ => {}
    }
    partes(s).into_iter().for_each(|s| asigna(s, v));
}
/// Cabeza del original que corresponde a cada bucle del C, por orden de aparición. Es una conjetura, por las
/// instrucciones de las que sale cada sentencia: si falla, no se demuestra.
pub(super) fn empareja(fl: &Flujo, c: &FuncionC) -> R<Vec<Destino>> {
    /// Bucle del C: instrucciones de su cuerpo y bucles que contiene.
    fn recorre(s: &S, dirs: &mut BTreeSet<u64>, v: &mut Vec<(BTreeSet<u64>, usize)>) {
        let propio = matches!(s, S::Mientras(..) | S::Hasta(..) | S::Bucle(..) | S::Para(..));
        let n = v.len();
        if propio {
            v.push((BTreeSet::new(), 0));
        }
        let mut mias = BTreeSet::new();
        if let S::Asigna(.., d) | S::Guarda(.., d) | S::Llama { dir: d, .. } = s {
            if *d != 0 { mias.insert(*d); }
        }
        partes(s).into_iter().for_each(|x| recorre(x, &mut mias, v));
        dirs.extend(&mias);
        if propio {
            v[n] = (mias, v.len() - n);
        }
    }
    let mut v = vec![];
    c.cuerpo.iter().for_each(|s| recorre(s, &mut BTreeSet::new(), &mut v));
    if v.len() != fl.lazos.len() {
        return Err(format!("el C tiene {} bucles que el original", if v.len() > fl.lazos.len() { "más" } else { "menos" }));
    }
    let cuerpos: Vec<BTreeSet<u64>> = fl.lazos.iter().map(|l| l.1.iter().map(|d| d.0).collect()).collect();
    let mut r: Vec<Option<usize>> = vec![None; v.len()];
    // De dentro afuera: el menor que contiene todas sus instrucciones y los de dentro.
    for k in (0..v.len()).rev() {
        let (dirs, n) = &v[k];
        let hijos: Vec<usize> = (k + 1..k + n).filter_map(|j| r[j]).collect();
        let libre = |j: usize| !r.contains(&Some(j));
        r[k] = (0..cuerpos.len()).rev().find(|j| libre(*j) && !dirs.is_empty() && dirs.is_subset(&cuerpos[*j]) && hijos.iter().all(|h| fl.lazos[*h].1.is_subset(&fl.lazos[*j].1)));
    }
    // Los que no tienen nada que los distinga, por orden de dirección.
    let mut libres: Vec<usize> = (0..cuerpos.len()).filter(|j| !r.contains(&Some(*j))).collect();
    libres.sort_by_key(|j| fl.lazos[*j].0);
    let mut libres = libres.into_iter();
    r.into_iter().map(|x| x.or_else(|| libres.next()).map(|j| fl.lazos[j].0).ok_or_else(|| "bucle sin pareja".to_string())).collect()
}
