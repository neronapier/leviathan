//! Las fórmulas del original con las que se aceptó una demostración, para poder evaluarlas con entradas concretas y
//! compararlas con una ejecución de verdad (`tests/cruzado.rs`).
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Punto {
    /// Llegada a un suceso, por su número: a la función llamada, o a la cabeza de un bucle desde fuera.
    Suceso(usize),
    /// Vuelta a la cabeza de un bucle desde dentro.
    Vuelta(usize),
    Retorno,
    Trampa,
}
#[derive(Clone, Debug)]
pub struct Escritura {
    pub guarda: Id,
    pub dir: Id,
    pub bytes: u64,
    pub val: Id,
    /// No es una escritura: tras este suceso la memoria es otra.
    pub suceso: Option<usize>,
}
/// Lo que el modelo dice que ha pasado al llegar a un punto si se cumple `guarda`.
#[derive(Clone, Debug)]
pub struct Parada {
    pub punto: Punto,
    pub guarda: Id,
    /// Registros que han cambiado; los demás conservan el valor de entrada. El `bool` dice si depende de algo sin
    /// definir.
    pub regs: Vec<(Reg, Id, bool)>,
    pub mem: Vec<Escritura>,
}
/// Qué es cada símbolo.
#[derive(Clone, Copy, Debug)]
pub enum Simbolo {
    /// Byte de memoria al entrar en la función (`None`) o tras un suceso.
    Byte(Id, Option<usize>),
    /// Registro, o ranura de tantos bytes desde la pila de entrada, en la última llegada a la cabeza de un bucle.
    Registro(usize, Reg),
    Ranura(usize, i64, u8),
    /// Resultado de una llamada: entero, de coma flotante o segunda mitad.
    Resultado(usize, u8),
}
#[derive(Clone, Debug)]
pub struct Hecho {
    /// Instrucción que llama, o cabeza del bucle.
    pub ins: u64,
    pub destino: Option<Id>,
    pub vuelve: bool,
    pub ret: Ret,
    /// Registros que la función llamada puede cambiar.
    pub cambia: Vec<Reg>,
    /// Bytes del marco que puede cambiar: los que están a su alcance y los que ya no tienen dueño (por debajo).
    pub visibles: Vec<i64>,
    pub muerto: i64,
    /// Instrucciones del bucle.
    pub cuerpo: BTreeSet<u64>,
}
#[derive(Clone)]
pub struct Resumen {
    pub g: Grafo,
    pub efectos: Vec<Efecto>,
    pub simbolos: BTreeMap<u32, Simbolo>,
    pub paradas: Vec<Parada>,
    pub hechos: Vec<Hecho>,
    /// Hay instrucciones que se repiten a sí mismas: no se puede parar en sus vueltas.
    pub repetidas: bool,
}
/// Como `demostrar_funcion`, y además devuelve las fórmulas usadas.
pub fn demostrar_y_resumir(e: &dyn Entorno, f: &Func, c: &FuncionC, esf: Esfuerzo) -> R<(Prueba, Resumen)> {
    let mut r = None;
    let p = demostrar(e, f, c, esf, Some(&mut r))?;
    Ok((p, r.ok_or("sin resumen")?))
}

/// Lo que las fórmulas dicen que devuelve un C sin llamadas, bucles ni memoria.
pub struct FormulaC {
    pub g: Grafo,
    pub efectos: Vec<Efecto>,
    pub valor: Id,
    /// Condiciones sin las que el C no tiene significado.
    pub pedidas: Vec<(&'static str, Id)>,
}
/// Fórmulas de `c` con los parámetros en `lugares`, para compararlas con su ejecución (`tests/tipos.rs`).
pub fn formula_c(e: &dyn Entorno, c: &FuncionC, lugares: &[Reg]) -> R<FormulaC> {
    let (promo, pistas) = (BTreeSet::new(), FxHashMap::default());
    let mut m = Mundo::nuevo(e, c, &promo, Esfuerzo { nodos: 200_000, ..Default::default() }, Hipotesis { unir: true, ..Default::default() }, u64::MAX, &pistas, &[]);
    let mut v = BTreeMap::new();
    for (r, (n, t)) in lugares.iter().zip(&c.params) {
        let x = m.g.reg(*r);
        v.insert(n.clone(), (m.ajusta(x, t.bits()), *t));
    }
    let mut sal = Salidas::default();
    let cae = m.lista(&c.cuerpo, Some(Est { guarda: Guarda::new(), v, mem: vec![], suc: BTreeSet::new() }), c, &mut sal)?;
    if cae.is_some() { return Err("no siempre devuelve".into()) }
    let valor = sal.fin.and_then(|x| x.v.get(RET).copied()).ok_or("no devuelve nada")?.0;
    Ok(FormulaC { g: m.g, efectos: m.efectos, valor, pedidas: m.pedidas })
}

impl Mundo<'_> {
    pub(super) fn resumen(&mut self, fl: &Flujo, fin: Option<&EstO>) -> Resumen {
        let num = |g: &Grafo, i: Id| if let Nodo::Tmp(t) = g.n(i) { Some(t) } else { None };
        let mut simbolos = BTreeMap::new();
        let nulo = Dir { base: vec![], off: 0 };
        let mut bytes: Vec<((Dir, usize), Id)> = self.bytes.iter().map(|(k, v)| (k.clone(), *v)).collect();
        bytes.sort_by_key(|x| x.1);
        for ((d, epoca), i) in bytes {
            let dir = self.distancia(&d, &nulo);
            if let Some(t) = num(&self.g, i) {
                simbolos.insert(t, Simbolo::Byte(dir, if epoca < 3 { None } else { Some((epoca - 3) / 2) }));
            }
        }
        let mut hechos = vec![];
        for s in 0..self.suc.len() {
            let ins = self.llamadas.iter().find(|x| *x.1 == s).map(|x| *x.0);
            let marco: Vec<i64> = if self.suc[s].marco { self.marco.map_or(vec![], |m| (m.0.max(self.desde)..m.0 + m.1 as i64).filter(|o| !self.oculto(*o)).collect()) } else { vec![] };
            let muerto = self.suc[s].muerto;
            hechos.push(if let (Some(l), Some(ins)) = (&self.suc[s].llamada, ins) {
                for (k, x) in [l.ent, l.flot, l.seg].into_iter().enumerate() {
                    if let Some(t) = num(&self.g, x) { simbolos.insert(t, Simbolo::Resultado(s, k as u8)); }
                }
                let p = &self.pistas[&ins];
                Hecho { ins, destino: Some(l.destino), vuelve: !p.firma.as_ref().is_some_and(|f| f.no_vuelve), ret: p.ret, cambia: self.conv.volatiles.iter().copied().filter(|r| p.cambia(*r)).collect(), visibles: marco, muerto, cuerpo: BTreeSet::new() }
            } else {
                let (h, l) = self.lazos.iter().find(|l| l.1.suceso == s).map_or((0, None), |l| (l.0.0, Some(l.1)));
                for (sitio, v, _) in l.into_iter().flat_map(|l| &l.sitios) {
                    let t = match self.g.n(*v) { Nodo::Un(_, x) => num(&self.g, x), _ => num(&self.g, *v) };
                    if let Some(t) = t {
                        simbolos.insert(t, match *sitio { Sitio::R(r) => Simbolo::Registro(s, r), Sitio::P(o, n) => Simbolo::Ranura(s, o, n) });
                    }
                }
                let cuerpo = fl.lazos.iter().find(|x| x.0.0 == h).map(|x| x.1.iter().map(|d| d.0).collect()).unwrap_or_default();
                Hecho { ins: h, destino: None, vuelve: true, ret: Ret::Nada, cambia: vec![], visibles: marco, muerto, cuerpo }
            });
        }
        let mut puntos: Vec<(Punto, Guarda, BTreeMap<Reg, (Id, Ty)>, Vec<usize>)> = vec![];
        for (n, s) in self.suc.iter().enumerate() {
            let regs = match &s.llamada {
                Some(l) => l.regs.clone(),
                None => self.lazos.values().find(|l| l.suceso == n).map(|l| l.entrada.v.clone()).unwrap_or_default(),
            };
            puntos.push((Punto::Suceso(n), s.guarda.clone(), regs, s.mem.clone()));
        }
        for l in self.lazos.values() {
            if let Some(v) = &l.vuelta { puntos.push((Punto::Vuelta(l.suceso), v.guarda.clone(), v.v.clone(), v.mem.clone())) }
        }
        puntos.extend(fin.map(|e| (Punto::Retorno, e.guarda.clone(), e.v.clone(), e.mem.clone())));
        puntos.extend(self.lado[ORIG].trampas.iter().map(|g| (Punto::Trampa, g.clone(), BTreeMap::new(), vec![])));
        let mut paradas = vec![];
        for (punto, g, v, mem) in puntos {
            let guarda = self.todas(g);
            let regs = v.into_iter().map(|(r, x)| (r, x.0, self.toca_pila(x.0) & BASURA != 0)).collect();
            let mem = mem.into_iter().map(|k| {
                let x = self.lado[ORIG].escr[k].clone();
                Escritura { guarda: self.todas(x.guarda), dir: self.distancia(&x.dir, &nulo), bytes: x.bytes, val: x.val, suceso: x.capa }
            }).collect();
            paradas.push(Parada { punto, guarda, regs, mem });
        }
        Resumen { g: self.g.clone(), efectos: self.efectos.clone(), simbolos, paradas, hechos, repetidas: fl.orden.iter().any(|d| (1..200).contains(&d.1)) }
    }
}
