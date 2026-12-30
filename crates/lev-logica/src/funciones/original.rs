//! Ejecución simbólica de las instrucciones.
use super::*;

/// Lo que el C dice de cada llamada, por la instrucción de la que sale. Solo orienta al ejecutar el original: el
/// destino y los argumentos se comprueban después.
pub(super) struct Pista {
    pub firma: Option<Firma>,
    pub ret: Ret,
    /// Dónde va cada argumento y con cuántos bits; `fijos` son los que dice la firma.
    pub args: Vec<(Lugar, u8)>,
    pub fijos: usize,
    /// De cada argumento sin parámetro: si es flotante y si ocupa 64 bits.
    pub vistos: Vec<(bool, bool)>,
}
impl Pista {
    /// ¿Puede la función llamada cambiar este registro volátil?
    pub fn cambia(&self, r: Reg) -> bool {
        self.firma.as_ref().and_then(|f| f.modifica).is_none_or(|m| m.tiene(r))
    }
}
pub(super) fn pistas(e: &dyn Entorno, c: &FuncionC) -> R<FxHashMap<u64, Pista>> {
    let mut r: FxHashMap<u64, Pista> = FxHashMap::default();
    let mut pend: Vec<&S> = c.cuerpo.iter().collect();
    while let Some(s) = pend.pop() {
        pend.extend(partes(s));
        let S::Llama { a, args, dir, ret, .. } = s else { continue };
        let firma = match a {
            Dest::Func(d, _) => e.firma(*d),
            Dest::Ranura(d, _) => e.importada(*d),
            Dest::Puntero(_) => None,
        };
        if firma.as_ref().is_some_and(|f| f.ret != *ret) {
            return Err("una llamada no devuelve lo que dice su firma".into());
        }
        let tipos: Vec<Ty> = args.iter().map(lev_nucleo::c::tipo).collect();
        let (args, fijos) = coloca(e.convenio(), firma.as_ref(), &tipos)?;
        let vistos = tipos[fijos..].iter().map(|t| (flotante(*t), t.bits() == 64)).collect();
        let p = Pista { firma, ret: *ret, args, fijos, vistos };
        if let Some(v) = r.get(dir) {
            if v.firma != p.firma || v.ret != p.ret || v.args != p.args || v.vistos != p.vistos {
                return Err("la misma llamada aparece de dos formas".into());
            }
        }
        r.insert(*dir, p);
    }
    Ok(r)
}
/// Lugar de cada argumento según el convenio.
fn coloca(conv: &Convenio, firma: Option<&Firma>, tipos: &[Ty]) -> R<(Vec<(Lugar, u8)>, usize)> {
    let fijos = firma.map_or(&[][..], |f| &f.params);
    if fijos.len() > tipos.len() || firma.is_some_and(|f| !f.variadica) && fijos.len() != tipos.len() {
        return Err("una llamada no lleva los argumentos de su firma".into());
    }
    let mut v = fijos.to_vec();
    let (mut ni, mut nf, mut np) = (0usize, 0usize, 0i64);
    for (l, _) in &v {
        match l {
            Lugar::Entero(k) => ni = ni.max(*k as usize + 1),
            Lugar::Flotante(k) => nf = nf.max(*k as usize + 1),
            Lugar::Pila(d) => np = np.max((d - conv.pila0) / conv.hueco + 1),
        }
    }
    for t in &tipos[fijos.len()..] {
        // Sin parámetro, un float se pasa como double.
        let t = if flotante(*t) { Ty::F(64) } else { promueve(*t) };
        if conv.comunes {
            if flotante(t) {
                return Err("coma flotante en una llamada sin firma de Win64".into());
            }
            nf = ni;
        }
        let l = if conv.var_pila && firma.is_some() {
            None
        } else if flotante(t) {
            nf += 1;
            (nf <= conv.flotantes.len()).then_some(Lugar::Flotante(nf as u8 - 1))
        } else {
            ni += 1;
            (ni <= conv.fijos).then_some(Lugar::Entero(ni as u8 - 1))
        };
        let l = l.unwrap_or_else(|| { np += 1; Lugar::Pila(conv.pila0 + (np - 1) * conv.hueco) });
        v.push((l, t.bits()));
    }
    Ok((v, fijos.len()))
}

/// Instrucciones alcanzables, en un orden en el que cada una va detrás de las que llevan a ella sin contar las
/// vueltas de los bucles.
pub(super) struct Flujo {
    pasos: FxHashMap<Destino, (Grafo, Paso)>,
    pub orden: Vec<Destino>,
    /// Cabeza de cada bucle y pasos que lo forman, de fuera adentro.
    pub lazos: Vec<(Destino, FxHashSet<Destino>)>,
    instr: BTreeMap<u64, Instr>,
}
/// Dirección de vuelta de una llamada final.
const FINAL: u64 = u64::MAX;
impl Flujo {
    pub fn nuevo(e: &dyn Entorno, dir: u64, pistas: &FxHashMap<u64, Pista>, tope: usize) -> R<Flujo> {
        let mut pasos: FxHashMap<Destino, (Grafo, Paso)> = FxHashMap::default();
        let mut instr = BTreeMap::new();
        let mut pend = vec![dir];
        let mut vistas = FxHashSet::default();
        while let Some(d) = pend.pop() {
            if !vistas.insert(d) {
                continue;
            }
            if vistas.len() > tope {
                return Err("demasiadas instrucciones".into());
            }
            let mut g = grafo(e.convenio());
            let (ps, i) = traducir(e, &mut g, d).map_err(|x| x.texto())?;
            instr.insert(d, i);
            for (k, mut p) in ps.into_iter().enumerate() {
                // Un salto a otra función del que el C hace una llamada: esa función vuelve a quien llamó a esta.
                let fuera = |x: &Destino| pistas.contains_key(&d) && x.0 != dir && x.0 != i.sigue() && e.es_funcion(x.0);
                let cola = |g: &mut Grafo, x: u64| Paso { efectos: vec![], regs: vec![], fin: Fin::Llama { a: g.k(x, 64), vuelve: FINAL } };
                let mut nuevos = vec![];
                match &mut p.fin {
                    Fin::Sigue(s) if fuera(s) => {
                        nuevos.push((Destino(d, 200), cola(&mut g, s.0)));
                        *s = Destino(d, 200);
                    }
                    Fin::Sigue(s) => pend.push(s.0),
                    Fin::Rama { si, no, .. } => for (s, n) in [(si, 200), (no, 201)] {
                        if fuera(s) {
                            nuevos.push((Destino(d, n), cola(&mut g, s.0)));
                            *s = Destino(d, n);
                        } else {
                            pend.push(s.0);
                        }
                    },
                    Fin::Llama { vuelve, .. } => if pistas.get(&d).is_some_and(|p| !p.firma.as_ref().is_some_and(|f| f.no_vuelve)) { pend.push(*vuelve) },
                    Fin::Indirecto(a) if pistas.contains_key(&d) => p.fin = Fin::Llama { a: *a, vuelve: FINAL },
                    Fin::Indirecto(_) => return Err("tiene saltos calculados".into()),
                    Fin::Retorna | Fin::RetornaA(_) | Fin::Trampa => {}
                }
                pasos.extend(nuevos.into_iter().map(|(n, p)| (n, (g.clone(), p))));
                pasos.insert(Destino(d, k as u8), (g.clone(), p));
            }
        }
        let sale = |d: &Destino| -> R<Vec<Destino>> {
            Ok(match &pasos.get(d).ok_or("salto a mitad de una instrucción")?.1.fin {
                Fin::Sigue(s) => vec![*s],
                Fin::Rama { si, no, .. } => vec![*si, *no],
                Fin::Llama { vuelve, .. } if *vuelve != FINAL && pasos.contains_key(&Destino(*vuelve, 0)) && pistas.contains_key(&d.0) => vec![Destino(*vuelve, 0)],
                _ => vec![],
            })
        };
        let ini = Destino(dir, 0);
        let mut color: FxHashMap<Destino, u8> = FxHashMap::default();
        let (mut orden, mut pila, mut vueltas) = (vec![], vec![ini], vec![]);
        let mut llegan: FxHashMap<Destino, Vec<Destino>> = FxHashMap::default();
        while let Some(&d) = pila.last() {
            match color.get(&d) {
                None => {
                    color.insert(d, 1);
                    for s in sale(&d)? {
                        llegan.entry(s).or_default().push(d);
                        match color.get(&s) {
                            Some(1) => vueltas.push((d, s)),
                            None => pila.push(s),
                            _ => {}
                        }
                    }
                }
                Some(1) => {
                    color.insert(d, 2);
                    orden.push(d);
                    pila.pop();
                }
                _ => {
                    pila.pop();
                }
            }
        }
        orden.reverse();
        let mut lazos: Vec<(Destino, FxHashSet<Destino>)> = vec![];
        for (d, h) in vueltas {
            let k = lazos.iter().position(|l| l.0 == h).unwrap_or_else(|| { lazos.push((h, [h].into_iter().collect())); lazos.len() - 1 });
            let mut pend = vec![d];
            while let Some(x) = pend.pop() {
                if lazos[k].1.insert(x) {
                    if x == ini {
                        return Err("tiene un bucle con varias entradas".into());
                    }
                    pend.extend(llegan.get(&x).into_iter().flatten());
                }
            }
        }
        // De una cabeza que no domina su bucle saldría un cuerpo con más entradas.
        for (h, cuerpo) in &lazos {
            if cuerpo.iter().filter(|x| *x != h).any(|x| llegan.get(x).into_iter().flatten().any(|p| !cuerpo.contains(p))) {
                return Err("tiene un bucle con varias entradas".into());
            }
        }
        lazos.sort_by_key(|l| (std::cmp::Reverse(l.1.len()), l.0));
        Ok(Flujo { pasos, orden, lazos, instr })
    }
    /// Las instrucciones que se demuestran son las que se recuperaron y las que ejecuta el verificador: las mismas, en
    /// las mismas direcciones y con la misma longitud; y cada bloque empieza y acaba en una de ellas.
    pub fn coteja(&self, f: &Func) -> R<()> {
        let igual = |a: &Instr, b: &Instr| match (a, b) {
            (Instr::X86(x), Instr::X86(y)) => x == y && x.ip() == y.ip() && x.len() == y.len() && x.code_size() == y.code_size(),
            (Instr::Fija(d, p, n), Instr::Fija(e, q, m)) => (d, p, n) == (e, q, m),
            _ => false,
        };
        if self.instr.len() != f.instrucciones.len() || !self.instr.iter().zip(&f.instrucciones).all(|(a, b)| a.0 == b.0 && igual(a.1, b.1)) {
            return Err("no lee las mismas instrucciones que se recuperaron".into());
        }
        // El 254 marca los bloques añadidos para las llamadas finales; el 255, la entrada vacía de una función que empieza
        // en la cabeza de un bucle.
        let entrada = |b: &lev_nucleo::func::Blq| b.dir == Destino(f.dir, 255) && b.ef.is_empty() && matches!(b.fin, FinB::Ir(_));
        if f.b.iter().any(|b| !self.instr.contains_key(&b.fin_dir) || b.dir.1 != 254 && !entrada(b) && !self.pasos.contains_key(&b.dir)) {
            return Err("los bloques recuperados no cuadran con las instrucciones".into());
        }
        Ok(())
    }
}

pub(super) type EstO = Est<Reg>;
impl Mundo<'_> {
    /// ¿Se sigue el valor de este registro? En x86-64, ni la x87 ni las mitades altas de los YMM.
    fn tratado(&self, r: Reg) -> bool {
        if self.conv.arq == Arq::Arm64 { !(200..=255).contains(&r.0) } else { r.0 < 64 }
    }
    /// Ejecuta las instrucciones. Devuelve el estado con el que retorna, si lo hace.
    pub(super) fn original(&mut self, fl: &Flujo) -> R<Option<EstO>> {
        let mut regs = BTreeMap::new();
        if self.conv.arq == Arq::X64 {
            regs.insert(Reg::DF, (self.k(0, 1), Ty::N(1)));
        }
        let mut llega: FxHashMap<Destino, Option<EstO>> = FxHashMap::default();
        if let Some(ini) = fl.orden.first() {
            llega.insert(*ini, Some(Est { guarda: Guarda::new(), v: regs, mem: vec![], suc: BTreeSet::new() }));
        }
        let mut fin: Option<EstO> = None;
        for d in &fl.orden {
            let Some(Some(mut e)) = llega.remove(d) else { continue };
            self.cabe()?;
            self.dentro = fl.lazos.iter().filter(|l| l.1.contains(d)).map(|l| l.0).collect();
            if let Some(l) = fl.lazos.iter().find(|l| l.0 == *d) {
                self.cabeza(fl, l, &mut e)?;
            }
            let (g, p) = &fl.pasos[d];
            let mut hecho: FxHashMap<Id, Id> = FxHashMap::default();
            let mut tmp: FxHashMap<u32, Id> = FxHashMap::default();
            for x in &p.efectos {
                match *x {
                    Efecto::Leer { t, w, dir } => {
                        let a = self.traer(g, dir, &e, &tmp, &mut hecho)?;
                        let da = self.dir(a);
                        let canario = self.conv.canario.map(|(r, off)| Dir { base: vec![(self.g.reg(r), 1)], off });
                        let v = if w == 64 && canario == Some(da) { self.g.reg(Reg::CANARIO) } else { self.leer(ORIG, &e, a, w)? };
                        tmp.insert(t, v);
                    }
                    Efecto::Escribir { w, dir, val } => {
                        let (a, v) = (self.traer(g, dir, &e, &tmp, &mut hecho)?, self.traer(g, val, &e, &tmp, &mut hecho)?);
                        let v = self.un(U::Trunc, v, w);
                        self.escribir(ORIG, &mut e, a, v)?;
                    }
                    Efecto::Dividir { q, r, signo, hi, lo, d, .. } => {
                        let (hi, lo, d) = (self.traer(g, hi, &e, &tmp, &mut hecho)?, self.traer(g, lo, &e, &tmp, &mut hecho)?, self.traer(g, d, &e, &tmp, &mut hecho)?);
                        let (a, b) = self.dividir(ORIG, &e.guarda, &e.suc, hi, lo, d, signo);
                        tmp.extend([(q, a), (r, b)]);
                    }
                }
            }
            let c = match p.fin {
                Fin::Rama { c, .. } => Some(self.traer(g, c, &e, &tmp, &mut hecho)?),
                Fin::Llama { a, .. } | Fin::RetornaA(a) => Some(self.traer(g, a, &e, &tmp, &mut hecho)?),
                _ => None,
            };
            let nuevos: Vec<(Reg, Id)> = p.regs.iter().map(|(r, v)| Ok((*r, self.traer(g, *v, &e, &tmp, &mut hecho)?))).collect::<R<_>>()?;
            for (r, v) in nuevos {
                if !self.tratado(r) {
                    return Err("usa registros que aún no se tratan".into());
                }
                e.v.insert(r, (v, Ty::N(r.ancho())));
            }
            let mut lleva = |m: &mut Self, s: Destino, e: Option<EstO>| {
                // Quien vuelve a la cabeza de un bucle en el que está cierra una vuelta.
                if m.dentro.contains(&s) {
                    if let Some(l) = m.lazos.get_mut(&s) {
                        let previo = l.vuelta.take();
                        let j = m.junta(previo, e);
                        if let Some(l) = m.lazos.get_mut(&s) { l.vuelta = j }
                        return;
                    }
                }
                let previo = llega.remove(&s).flatten();
                let j = m.junta(previo, e);
                llega.insert(s, j);
            };
            let c = c.ok_or("falta un valor");
            match &p.fin {
                Fin::Sigue(s) => lleva(self, *s, Some(e)),
                Fin::Rama { si, no, .. } => {
                    let c = c?;
                    let nc = self.no(c);
                    let (a, b) = (self.con(&e, c), self.con(&e, nc));
                    lleva(self, *si, a);
                    lleva(self, *no, b);
                }
                Fin::Trampa => self.lado[ORIG].trampas.push(e.guarda),
                Fin::Llama { vuelve, .. } => {
                    let Some(e) = self.llama_o(e, d.0, c?, *vuelve == FINAL)? else { continue };
                    if *vuelve == FINAL { fin = self.junta(fin, Some(e)) } else { lleva(self, Destino(*vuelve, 0), Some(e)) }
                }
                Fin::RetornaA(_) => {
                    let r = self.conv.enlace.ok_or("vuelve a un registro")?;
                    let (a, b) = (c?, self.g.reg(r));
                    self.igual(&e.guarda, a, b, "no vuelve a quien lo llamó");
                    fin = self.junta(fin, Some(e));
                }
                Fin::Indirecto(_) => return Err("tiene saltos calculados".into()),
                Fin::Retorna => fin = self.junta(fin, Some(e)),
            }
        }
        self.dentro.clear();
        Ok(fin)
    }
    /// Añade un suceso y la capa de memoria que deja en el original.
    fn suceso(&mut self, e: &mut EstO, s: Suceso) -> usize {
        let n = self.suc.len();
        self.suc.push(s);
        self.pon_capa(ORIG, e, n);
        n
    }
    pub(super) fn pon_capa<K: Clave>(&mut self, l: usize, e: &mut Est<K>, s: usize) {
        e.mem.push(self.lado[l].escr.len());
        let val = self.k(0, 8);
        self.lado[l].escr.push(Acceso { guarda: e.guarda.clone(), dir: Dir { base: vec![], off: 0 }, bytes: 0, val, capa: Some(s), suc: e.suc.clone() });
        e.suc.insert(s);
    }
    fn llama_o(&mut self, mut e: EstO, ins: u64, destino: Id, cola: bool) -> R<Option<EstO>> {
        let conv = self.conv;
        let Some(p) = self.pistas.get(&ins) else {
            // Vale si se demuestra que no se alcanza, como la del aviso del canario.
            if e.guarda.is_empty() {
                return Err(FALTA.into());
            }
            let nunca = self.k(0, 1);
            self.pide(&e.guarda, nunca, FALTA);
            return Ok(None);
        };
        let sp = self.reg(&e, conv.sp);
        let (d, rsp) = (self.dir(sp), self.g.reg(conv.sp));
        if d.base != [(rsp, 1)] {
            return Err("llama con una pila de tamaño variable".into());
        }
        let sp = d.off as i64;
        if !(-MARCO..=0).contains(&sp) || cola && sp != 0 {
            return Err("llama con la pila donde no se espera".into());
        }
        if let (true, Some(r)) = (cola, conv.enlace) {
            let (a, b) = (self.reg(&e, r), self.g.reg(r));
            self.igual(&e.guarda, a, b, "no vuelve a quien lo llamó");
        }
        self.sin_df(&e.v, &e.guarda);
        // La función llamada dispone de lo que hay bajo su pila, de la dirección de retorno y de sus argumentos.
        let args = p.args.iter().map(|a| if let Lugar::Pila(d) = a.0 { d + 8 } else { 0 }).max().unwrap_or(0);
        let muerto = if cola { sp } else { sp + args.max(conv.pila0).max(conv.ret_pila) };
        let ((_, ent), (_, flot), (_, seg)) = (self.g.tmp(64), self.g.tmp(64), self.g.tmp(64));
        let escapa = self.hip.escapa;
        for x in [ent, flot, seg] {
            self.pila.insert(x, if escapa { DUDOSO } else { 0 });
        }
        // El C nombra la función a la que lleva el trampolín.
        let destino = match self.g.constante(destino) { Some(d) => { let d = self.e.destino(d); self.k(d, 64) }, None => destino };
        let l = Llamada { destino, regs: e.v.clone(), sp, ent, flot, seg };
        let s = Suceso { ajena: true, marco: escapa, muerto, borra: true, guarda: e.guarda.clone(), mem: e.mem.clone(), llamada: Some(l), copias: vec![] };
        let s = self.suceso(&mut e, s);
        self.llamadas.insert(ins, s);
        self.marca(|b| { b.ajena = true; b.muerto = b.muerto.max(Some(muerto)); });
        if p.firma.as_ref().is_some_and(|f| f.no_vuelve) {
            return Ok(None);
        }
        for r in conv.volatiles {
            if !self.tratado(*r) || !p.cambia(*r) {
                continue;
            }
            let v = self.g.indef(r.ancho());
            e.v.insert(*r, (v, Ty::N(r.ancho())));
        }
        let k = self.k(conv.ret_pila as u64, 64);
        let n = self.g.reg(conv.sp);
        let ks = self.k(sp as u64, 64);
        let n = self.bin(B::Add, n, ks);
        let n = self.bin(B::Add, n, k);
        e.v.insert(conv.sp, (n, Ty::N(64)));
        let mut pon = |m: &mut Self, r: Reg, v: Id, w: u8| {
            // De un resultado corto, los bits de arriba no significan nada.
            let v = if w < 64 {
                let (b, c, k) = (m.ajusta(v, w), m.g.indef(64), m.k(w as u64, 64));
                let (b, c) = (m.ajusta(b, 64), m.bin(B::Shl, c, k));
                m.bin(B::Or, b, c)
            } else { v };
            e.v.insert(r, (v, Ty::N(64)));
        };
        match (p.ret, conv.flot) {
            (Ret::Entero(w), _) => pon(self, conv.ent, ent, w),
            (Ret::Flotante(w), Some(r)) => pon(self, r, flot, w),
            (Ret::Par, _) => { pon(self, conv.ent, ent, 64); pon(self, conv.seg, seg, 64) }
            (Ret::Desconocido, r) => { pon(self, conv.ent, ent, 64); if let Some(r) = r { pon(self, r, flot, 64) } }
            _ => {}
        }
        Ok(Some(e))
    }

    // ---- Bucles ----

    pub(super) fn en_sitio(&mut self, e: &EstO, s: Sitio) -> R<Id> {
        match s {
            Sitio::R(r) => Ok(self.reg(e, r)),
            Sitio::P(o, n) => {
                let d = Dir { base: vec![(self.g.reg(self.conv.sp), 1)], off: o as u64 };
                self.valor(ORIG, &e.mem, &e.guarda, &d, n as u64)
            }
        }
    }
    /// Sitios que el bucle puede cambiar: los registros que escribe y las ranuras del marco.
    fn cambian(&self, fl: &Flujo, l: &(Destino, FxHashSet<Destino>)) -> Vec<Sitio> {
        let mut v: BTreeSet<Sitio> = BTreeSet::new();
        for d in &l.1 {
            let p = &fl.pasos[d].1;
            v.extend(p.regs.iter().map(|r| Sitio::R(r.0)));
            if matches!(p.fin, Fin::Llama { .. }) {
                let p = self.pistas.get(&d.0);
                v.extend(self.conv.volatiles.iter().filter(|r| self.tratado(**r) && p.is_none_or(|p| p.cambia(**r))).chain([&self.conv.sp]).map(|r| Sitio::R(*r)));
            }
        }
        // Las ranuras, como se escriben; las que se solapan, juntas si caben en una palabra.
        let mut grupos: Vec<(i64, i64)> = vec![];
        for (o, n) in self.hip.bucles.get(&l.0).into_iter().flat_map(|b| &b.ranuras) {
            match grupos.last_mut() {
                Some(g) if *o < g.1 => g.1 = g.1.max(o + *n as i64),
                _ => grupos.push((*o, o + *n as i64)),
            }
        }
        for (a, z) in grupos {
            if z - a <= 8 { v.insert(Sitio::P(a, (z - a) as u8)); } else { v.extend((a..z).map(|o| Sitio::P(o, 1))) }
        }
        v.into_iter().collect()
    }
    /// Llegada a la cabeza de un bucle: lo que cambia pasa a valer cualquier cosa que cumpla las hipótesis.
    fn cabeza(&mut self, fl: &Flujo, l: &(Destino, FxHashSet<Destino>), e: &mut EstO) -> R<()> {
        let entrada = e.clone();
        let (ajena, marco, muerto) = self.hip.bucles.get(&l.0).map_or((false, false, i64::MIN), |b| (b.ajena, b.marco, b.muerto.unwrap_or(i64::MIN)));
        let borra = l.1.iter().any(|d| matches!(fl.pasos[d].1.fin, Fin::Llama { .. }));
        let s = Suceso { ajena, marco, muerto, borra, guarda: e.guarda.clone(), mem: e.mem.clone(), llamada: None, copias: vec![] };
        let suceso = self.suceso(e, s);
        let formas = self.hip.bucles.get(&l.0).map(|b| b.formas.clone()).unwrap_or_default();
        let mut sitios = vec![];
        let mut valores: FxHashMap<Sitio, Id> = FxHashMap::default();
        for s in self.cambian(fl, l) {
            let Some((forma, bits, rep)) = formas.get(&s).copied() else { continue };
            let antes = self.en_sitio(&entrada, s)?;
            let w = self.g.w(antes);
            let v = if let Some(v) = valores.get(&rep) { *v } else {
                let n = match forma { Forma::Ceros(n) | Forma::Signo(n) => n.min(w) };
                let t = self.g.tmp(n).1;
                self.pila.insert(t, bits);
                let v = self.un(if matches!(forma, Forma::Ceros(_)) { U::Zext } else { U::Sext }, t, w);
                valores.insert(rep, v);
                v
            };
            if self.g.w(v) != w {
                return Err("un bucle guarda valores de distinto tamaño en el mismo sitio".into());
            }
            sitios.push((s, v, antes));
        }
        for (s, v, _) in &sitios {
            match *s {
                Sitio::R(r) => { e.v.insert(r, (*v, Ty::N(r.ancho()))); }
                Sitio::P(o, n) => {
                    let dir = Dir { base: vec![(self.g.reg(self.conv.sp), 1)], off: o as u64 };
                    e.mem.push(self.lado[ORIG].escr.len());
                    self.lado[ORIG].escr.push(Acceso { guarda: e.guarda.clone(), dir, bytes: n as u64, val: *v, capa: None, suc: e.suc.clone() });
                }
            }
        }
        self.lazos.insert(l.0, Lazo { suceso, entrada, vuelta: None, sitios, vuelta_c: None, vars: vec![] });
        Ok(())
    }
    /// Debilita las hipótesis que alguna vuelta no conserva.
    pub(super) fn ajusta_formas(&mut self, fl: &Flujo) -> R<()> {
        for l in &fl.lazos {
            let Some(z) = self.lazos.get(&l.0) else { continue };
            let Some(vuelta) = z.vuelta.clone() else { continue };
            let entrada = z.entrada.clone();
            let mut grupos: BTreeMap<(Option<Sitio>, Id, Id), Sitio> = BTreeMap::new();
            let viejas = self.hip.bucles.entry(l.0).or_default().formas.clone();
            let mut nuevas = BTreeMap::new();
            for s in self.cambian(fl, l) {
                let (a, b) = (self.en_sitio(&entrada, s)?, self.en_sitio(&vuelta, s)?);
                let previa = viejas.get(&s).copied();
                if previa.is_none() && (a == b || self.dir_igual(a, b)) {
                    continue;
                }
                let w = self.g.w(a);
                let sube = |n: u8| [1, 8, 16, 32].into_iter().find(|k| n <= *k).unwrap_or(64).min(w);
                let n = sube(self.anchura(a, 12).max(self.anchura(b, 12)));
                let forma = match previa.map(|p| p.0) {
                    None | Some(Forma::Ceros(_)) => {
                        let n = n.max(if let Some((Forma::Ceros(k), ..)) = previa { k } else { 0 });
                        if n == w { [8, 16, 32].into_iter().find(|k| *k < w && self.con_signo(a, *k, 12) && self.con_signo(b, *k, 12)).map_or(Forma::Ceros(w), Forma::Signo) } else { Forma::Ceros(n) }
                    }
                    Some(Forma::Signo(k)) => if self.con_signo(a, k, 12) && self.con_signo(b, k, 12) { Forma::Signo(k) } else { Forma::Ceros(w) },
                };
                // Con una forma con signo ya descartada no se vuelve a probar.
                let forma = if previa.is_some_and(|p| p.0 == Forma::Ceros(w)) { Forma::Ceros(w) } else { forma };
                let bits = self.toca_pila(a) | self.toca_pila(b) | previa.map_or(0, |p| p.1);
                let rep = *grupos.entry((previa.map(|p| p.2), a, b)).or_insert(s);
                nuevas.insert(s, (forma, bits, rep));
            }
            // En un grupo todos tienen los mismos valores, así que la forma también es la misma; los de los que
            // ya no se sabe nada conservan la suya.
            for (s, f) in &viejas {
                nuevas.entry(*s).or_insert(*f);
            }
            if nuevas != viejas {
                self.rehacer = true;
                if let Some(b) = self.hip.bucles.get_mut(&l.0) { b.formas = nuevas }
            }
        }
        Ok(())
    }
    fn dir_igual(&mut self, a: Id, b: Id) -> bool {
        self.g.w(a) == 64 && self.dir(a) == self.dir(b)
    }
    /// Valor de un nodo de la instrucción en el estado `e`.
    fn traer(&mut self, g: &Grafo, i: Id, e: &EstO, tmp: &FxHashMap<u32, Id>, hecho: &mut FxHashMap<Id, Id>) -> R<Id> {
        let mut pila = vec![i];
        while let Some(&x) = pila.last() {
            if hecho.contains_key(&x) {
                pila.pop();
                continue;
            }
            let faltan: Vec<Id> = lev_nucleo::func::hijos(g.n(x)).into_iter().filter(|h| !hecho.contains_key(h)).collect();
            if !faltan.is_empty() {
                pila.extend(faltan);
                continue;
            }
            let w = g.w(x);
            let v = match g.n(x) {
                Nodo::Const(k) => self.k(k, w),
                Nodo::Reg(r) if !self.tratado(r) => return Err("usa registros que aún no se tratan".into()),
                Nodo::Reg(r) => self.reg(e, r),
                Nodo::Tmp(t) => *tmp.get(&t).ok_or("temporal sin definir")?,
                Nodo::Indef(_) => self.g.indef(w),
                Nodo::Un(op, a) => self.un(op, hecho[&a], w),
                Nodo::Bin(op, a, b) => self.bin(op, hecho[&a], hecho[&b]),
                Nodo::Si(c, a, b) => self.si(hecho[&c], hecho[&a], hecho[&b]),
                #[allow(unreachable_patterns)]
                _ => return Err("operación que aún no se trata".into()),
            };
            hecho.insert(x, v);
        }
        Ok(hecho[&i])
    }
}
