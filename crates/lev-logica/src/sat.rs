//! Solucionador SAT propio (CDCL) sobre las puertas de un `Aig`, incremental y con registro LRAT.
use crate::aig::{Aig, Lit};
use crate::lrat::Prueba;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fallo {
    /// Se agotaron el tiempo, los conflictos o el espacio de la prueba.
    Limite,
    /// Incoherencia del propio solucionador.
    Interno(&'static str),
}
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Res {
    Sat,
    /// No hay solución con esas suposiciones; la cláusula (sus negaciones) queda registrada.
    Insat(Vec<Lit>),
}

#[derive(Clone, Copy)]
struct Clau {
    ini: u32,
    n: u32,
    id: u32,
    /// Calidad de una cláusula aprendida; 0 si es original o permanente.
    lbd: u32,
}
#[derive(Clone, Copy)]
struct Vigia {
    c: u32,
    otro: Lit,
}
const NADA: u32 = u32::MAX;

pub struct Sat {
    lits: Vec<Lit>,
    cl: Vec<Clau>,
    vigias: Vec<Vec<Vigia>>,
    /// 0 libre, 1 cierto, 2 falso, por variable.
    val: Vec<u8>,
    nivel: Vec<u32>,
    razon: Vec<u32>,
    /// Identificador de la cláusula unitaria de una variable fijada en el nivel 0.
    unidad: Vec<u32>,
    fase: Vec<bool>,
    cargada: Vec<bool>,
    pista: Vec<Lit>,
    niveles: Vec<usize>,
    cabeza: usize,
    base: usize,
    act: Vec<f64>,
    inc: f64,
    monton: Vec<u32>,
    pos: Vec<u32>,
    marca: Vec<u8>,
    sig_id: u32,
    aprendidas: usize,
    tope_aprendidas: usize,
    pub prueba: Prueba,
    pub conflictos: u64,
    /// Tope de la prueba, en palabras de 32 bits.
    pub memoria: usize,
}

impl Default for Sat {
    fn default() -> Self {
        Self {
            lits: vec![], cl: vec![], vigias: vec![], val: vec![], nivel: vec![], razon: vec![], unidad: vec![], fase: vec![],
            cargada: vec![], pista: vec![], niveles: vec![], cabeza: 0, base: 0, act: vec![], inc: 1.0, monton: vec![],
            pos: vec![], marca: vec![], sig_id: 0, aprendidas: 0, tope_aprendidas: 8000, prueba: Prueba::default(),
            conflictos: 0, memoria: 60_000_000,
        }
    }
}

impl Sat {
    fn v(&self, l: Lit) -> u8 {
        let v = self.val[l.var()];
        if v == 0 { 0 } else { v ^ if l.neg() { 3 } else { 0 } }
    }
    pub fn conoce(&self, l: Lit) -> bool {
        self.cargada.get(l.var()).copied().unwrap_or(false)
    }
    /// Valor de una variable en la última solución.
    pub fn modelo(&self, var: usize) -> bool {
        self.fase.get(var).copied().unwrap_or(false)
    }
    /// Carga las puertas del cono de `raices` que falten.
    pub fn cargar(&mut self, g: &Aig, raices: &[Lit]) -> Result<(), Fallo> {
        self.volver(0);
        let n = g.tam();
        if self.val.len() < n {
            self.val.resize(n, 0);
            self.nivel.resize(n, 0);
            self.razon.resize(n, NADA);
            self.unidad.resize(n, 0);
            self.fase.resize(n, false);
            self.cargada.resize(n, false);
            self.act.resize(n, 0.0);
            self.pos.resize(n, NADA);
            self.marca.resize(n, 0);
            self.vigias.resize(2 * n, vec![]);
        }
        let mut pila: Vec<usize> = raices.iter().map(|l| l.var()).collect();
        let mut nuevas = vec![];
        while let Some(v) = pila.pop() {
            if v == 0 || std::mem::replace(&mut self.cargada[v], true) {
                continue;
            }
            nuevas.push(v);
            if let Some((a, b)) = g.puerta(v) {
                pila.extend([a.var(), b.var()]);
            }
        }
        nuevas.sort_unstable();
        for v in nuevas {
            self.meter(v as u32);
            let Some((a, b)) = g.puerta(v) else { continue };
            let n = Lit(2 * v as u32);
            // n = no(c y x) y no(no c y z), es decir, si c entonces no x, si no, no z.
            let mux = match (a.neg() && b.neg(), g.puerta(a.var()), g.puerta(b.var())) {
                (true, Some((p, q)), Some((r, s))) => {
                    [(p, q, r, s), (p, q, s, r), (q, p, r, s), (q, p, s, r)].into_iter().find(|t| t.0 == !t.2).map(|(c, x, _, z)| (c, !x, !z))
                }
                _ => None,
            };
            if let Some((c, x, z)) = mux {
                for cl in [vec![!c, !x, n], vec![!c, x, !n], vec![c, !z, n], vec![c, z, !n], vec![!x, !z, n], vec![x, z, !n]] {
                    self.original(cl, v)?;
                }
            }
            for cl in [vec![!n, a], vec![!n, b], vec![n, !a, !b]] {
                self.original(cl, v)?;
            }
        }
        Ok(())
    }
    fn original(&mut self, mut c: Vec<Lit>, var: usize) -> Result<(), Fallo> {
        c.sort_unstable();
        c.dedup();
        if c.windows(2).any(|w| w[0] == !w[1]) {
            return Ok(());
        }
        let id = self.nuevo_id()?;
        let crudo: Vec<u32> = c.iter().map(|l| l.0).collect();
        self.prueba.original(id, &crudo, var as u32);
        self.poner(c, id, 0)
    }
    fn nuevo_id(&mut self) -> Result<u32, Fallo> {
        if self.prueba.datos.len() > self.memoria {
            return Err(Fallo::Limite);
        }
        self.sig_id += 1;
        Ok(self.sig_id)
    }
    /// Añade una cláusula ya registrada, en el nivel 0.
    fn poner(&mut self, mut c: Vec<Lit>, id: u32, lbd: u32) -> Result<(), Fallo> {
        // Primero los literales que no son falsos.
        c.sort_by_key(|l| self.v(*l) == 2);
        let libres = c.iter().filter(|l| self.v(**l) != 2).count();
        match (c.len(), libres) {
            (_, 0) => return Err(Fallo::Interno("circuito contradictorio")),
            (1, _) => {
                if self.v(c[0]) == 0 {
                    self.unidad[c[0].var()] = id;
                    self.asignar(c[0], NADA);
                }
                return Ok(());
            }
            _ => {}
        }
        let ini = self.lits.len() as u32;
        let k = self.cl.len() as u32;
        self.vigias[(!c[0]).0 as usize].push(Vigia { c: k, otro: c[1] });
        self.vigias[(!c[1]).0 as usize].push(Vigia { c: k, otro: c[0] });
        self.cl.push(Clau { ini, n: c.len() as u32, id, lbd });
        self.aprendidas += (lbd > 0) as usize;
        self.lits.extend(&c);
        if libres == 1 && self.v(c[0]) == 0 {
            self.asignar(c[0], k);
        }
        Ok(())
    }
    fn asignar(&mut self, l: Lit, razon: u32) {
        let v = l.var();
        self.val[v] = 1 + l.neg() as u8;
        self.nivel[v] = self.niveles.len() as u32;
        self.razon[v] = razon;
        self.pista.push(l);
    }
    fn volver(&mut self, nivel: usize) {
        if self.niveles.len() > nivel {
            let hasta = self.niveles[nivel];
            while self.pista.len() > hasta {
                let l = self.pista.pop().unwrap();
                let v = l.var();
                self.fase[v] = !l.neg();
                self.val[v] = 0;
                self.razon[v] = NADA;
                self.meter(v as u32);
            }
            self.niveles.truncate(nivel);
            self.cabeza = hasta;
        }
    }
    fn propagar(&mut self) -> Option<u32> {
        while self.cabeza < self.pista.len() {
            let p = self.pista[self.cabeza];
            self.cabeza += 1;
            let falso = !p;
            let mut vs = std::mem::take(&mut self.vigias[p.0 as usize]);
            let (mut i, mut j) = (0, 0);
            let mut conflicto = None;
            'vigias: while i < vs.len() {
                let w = vs[i];
                i += 1;
                if self.v(w.otro) == 1 {
                    vs[j] = w;
                    j += 1;
                    continue;
                }
                let k = self.cl[w.c as usize];
                let (a, z) = (k.ini as usize, (k.ini + k.n) as usize);
                if self.lits[a] == falso {
                    self.lits.swap(a, a + 1);
                }
                let primero = self.lits[a];
                let nw = Vigia { c: w.c, otro: primero };
                if primero != w.otro && self.v(primero) == 1 {
                    vs[j] = nw;
                    j += 1;
                    continue;
                }
                for q in a + 2..z {
                    let l = self.lits[q];
                    if self.v(l) != 2 {
                        self.lits.swap(a + 1, q);
                        self.vigias[(!l).0 as usize].push(nw);
                        continue 'vigias;
                    }
                }
                vs[j] = nw;
                j += 1;
                if self.v(primero) == 2 {
                    conflicto = Some(w.c);
                    while i < vs.len() {
                        vs[j] = vs[i];
                        i += 1;
                        j += 1;
                    }
                } else {
                    self.asignar(primero, w.c);
                }
            }
            vs.truncate(j);
            self.vigias[p.0 as usize] = vs;
            if conflicto.is_some() {
                return conflicto;
            }
        }
        None
    }
    fn clausula(&self, c: u32) -> &[Lit] {
        let k = self.cl[c as usize];
        &self.lits[k.ini as usize..(k.ini + k.n) as usize]
    }
    /// Da una cláusula unitaria registrada a cada variable fijada en el nivel 0.
    fn fijar_unidades(&mut self) -> Result<(), Fallo> {
        while self.base < self.pista.len() {
            let l = self.pista[self.base];
            self.base += 1;
            let (v, r) = (l.var(), self.razon[l.var()]);
            if r == NADA {
                continue;
            }
            let mut pistas: Vec<u32> = self.clausula(r).iter().filter(|x| **x != l).map(|x| self.unidad[x.var()]).collect();
            pistas.push(self.cl[r as usize].id);
            let id = self.nuevo_id()?;
            self.prueba.derivada(id, &[l.0], &pistas);
            self.unidad[v] = id;
            self.razon[v] = NADA;
        }
        Ok(())
    }
    /// Registra `c`, que se sigue de que `conflicto` quede falsa, reuniendo las razones necesarias.
    fn registrar(&mut self, c: &[Lit], conflicto: u32) -> Result<u32, Fallo> {
        for l in c {
            self.marca[l.var()] |= 2;
        }
        let mut pila: Vec<usize> = self.clausula(conflicto).iter().map(|l| l.var()).collect();
        let (mut vistas, mut unidades, mut razones) = (vec![], vec![], vec![]);
        let mut mal = false;
        while let Some(v) = pila.pop() {
            if self.marca[v] & 6 != 0 {
                continue;
            }
            self.marca[v] |= 4;
            vistas.push(v);
            if self.nivel[v] == 0 {
                unidades.push(self.unidad[v]);
            } else if self.razon[v] == NADA {
                mal = true;
            } else {
                razones.push(v);
                pila.extend(self.clausula(self.razon[v]).iter().map(|l| l.var()));
            }
        }
        for v in vistas {
            self.marca[v] &= !4;
        }
        for l in c {
            self.marca[l.var()] &= !2;
        }
        if mal {
            return Err(Fallo::Interno("cláusula aprendida sin justificación"));
        }
        // Las razones se aplican en el orden en que se propagaron.
        let mut orden: Vec<(u32, u32, u32)> = razones.iter().map(|&v| (self.nivel[v], 0, self.cl[self.razon[v] as usize].id)).collect();
        let marcadas: rustc_hash::FxHashMap<usize, usize> = razones.iter().enumerate().map(|(i, v)| (*v, i)).collect();
        let desde = self.niveles[razones.iter().map(|v| self.nivel[*v] as usize).min().unwrap_or(1) - 1];
        for (k, l) in self.pista[desde..].iter().enumerate() {
            if let Some(i) = marcadas.get(&l.var()) {
                orden[*i].1 = k as u32;
            }
        }
        orden.sort_unstable();
        let mut pistas = unidades;
        pistas.extend(orden.iter().map(|o| o.2));
        pistas.push(self.cl[conflicto as usize].id);
        let id = self.nuevo_id()?;
        let crudo: Vec<u32> = c.iter().map(|l| l.0).collect();
        self.prueba.derivada(id, &crudo, &pistas);
        Ok(id)
    }
    fn analizar(&mut self, conflicto: u32) -> (Vec<Lit>, usize, u32) {
        let actual = self.niveles.len() as u32;
        let mut sal = vec![Lit(0)];
        let mut tocadas = vec![];
        let (mut abiertos, mut c, mut i) = (0, conflicto, self.pista.len());
        let mut p = None;
        loop {
            let k = self.cl[c as usize];
            for q in k.ini..k.ini + k.n {
                let l = self.lits[q as usize];
                let v = l.var();
                if Some(l) == p || self.marca[v] & 1 != 0 || self.nivel[v] == 0 {
                    continue;
                }
                self.marca[v] |= 1;
                tocadas.push(v);
                self.subir(v);
                if self.nivel[v] == actual {
                    abiertos += 1;
                } else {
                    sal.push(l);
                }
            }
            loop {
                i -= 1;
                if self.marca[self.pista[i].var()] & 1 != 0 {
                    break;
                }
            }
            let l = self.pista[i];
            p = Some(l);
            abiertos -= 1;
            if abiertos == 0 {
                sal[0] = !l;
                break;
            }
            c = self.razon[l.var()];
        }
        // Quita los literales que ya implican los demás.
        // marca: 1 en la cláusula o implicado, 8 no implicado.
        let mut j = 1;
        for q in 1..sal.len() {
            let l = sal[q];
            if self.razon[l.var()] == NADA || !self.sobra(l.var(), &mut tocadas) {
                sal[j] = l;
                j += 1;
            }
        }
        sal.truncate(j);
        for v in tocadas {
            self.marca[v] = 0;
        }
        let mut nivel = 0;
        if sal.len() > 1 {
            let m = (1..sal.len()).max_by_key(|q| self.nivel[sal[*q].var()]).unwrap();
            sal.swap(1, m);
            nivel = self.nivel[sal[1].var()] as usize;
        }
        let mut ns: Vec<u32> = sal.iter().map(|l| self.nivel[l.var()]).collect();
        ns.sort_unstable();
        ns.dedup();
        (sal, nivel, ns.len() as u32)
    }
    fn sobra(&mut self, v: usize, tocadas: &mut Vec<usize>) -> bool {
        let mut pila = vec![v];
        let desde = tocadas.len();
        while let Some(x) = pila.pop() {
            let k = self.cl[self.razon[x] as usize];
            for q in k.ini..k.ini + k.n {
                let y = self.lits[q as usize].var();
                if y == x || self.nivel[y] == 0 || self.marca[y] & 1 != 0 {
                    continue;
                }
                if self.razon[y] == NADA || self.marca[y] & 8 != 0 {
                    for t in &tocadas[desde..] {
                        self.marca[*t] = 8;
                    }
                    return false;
                }
                self.marca[y] |= 1;
                tocadas.push(y);
                pila.push(y);
            }
        }
        true
    }

    // Montón de variables por actividad.
    fn antes(&self, a: u32, b: u32) -> bool {
        self.act[a as usize] > self.act[b as usize]
    }
    fn meter(&mut self, v: u32) {
        if self.pos[v as usize] == NADA && self.cargada[v as usize] {
            self.pos[v as usize] = self.monton.len() as u32;
            self.monton.push(v);
            self.flotar(self.monton.len() - 1);
        }
    }
    fn flotar(&mut self, mut i: usize) {
        while i > 0 && self.antes(self.monton[i], self.monton[(i - 1) / 2]) {
            self.trocar(i, (i - 1) / 2);
            i = (i - 1) / 2;
        }
    }
    fn trocar(&mut self, i: usize, j: usize) {
        self.monton.swap(i, j);
        self.pos[self.monton[i] as usize] = i as u32;
        self.pos[self.monton[j] as usize] = j as u32;
    }
    fn sacar(&mut self) -> Option<u32> {
        let v = *self.monton.first()?;
        let u = self.monton.pop().unwrap();
        self.pos[v as usize] = NADA;
        if u != v {
            self.monton[0] = u;
            self.pos[u as usize] = 0;
            let mut i = 0;
            loop {
                let mut m = i;
                for h in [2 * i + 1, 2 * i + 2] {
                    if h < self.monton.len() && self.antes(self.monton[h], self.monton[m]) {
                        m = h;
                    }
                }
                if m == i {
                    break;
                }
                self.trocar(i, m);
                i = m;
            }
        }
        Some(v)
    }
    fn subir(&mut self, v: usize) {
        self.act[v] += self.inc;
        if self.act[v] > 1e100 {
            self.act.iter_mut().for_each(|a| *a *= 1e-100);
            self.inc *= 1e-100;
        }
        if self.pos[v] != NADA {
            self.flotar(self.pos[v] as usize);
        }
    }

    /// Olvida la mitad peor de las cláusulas aprendidas y compacta. Solo en el nivel 0.
    fn podar(&mut self) {
        let mut orden: Vec<(u32, u32, usize)> =
            self.cl.iter().enumerate().filter(|(_, c)| c.lbd > 2).map(|(i, c)| (c.lbd, c.n, i)).collect();
        // A igual calidad, sobreviven las más recientes.
        orden.sort_unstable_by_key(|o| (o.0, o.1, usize::MAX - o.2));
        let mut fuera = vec![false; self.cl.len()];
        for o in &orden[orden.len() / 2..] {
            fuera[o.2] = true;
        }
        let (mut lits, mut cl) = (Vec::with_capacity(self.lits.len()), vec![]);
        self.vigias.iter_mut().for_each(Vec::clear);
        self.aprendidas = 0;
        for i in 0..self.cl.len() {
            let c = self.cl[i];
            let t = &self.lits[c.ini as usize..(c.ini + c.n) as usize];
            if fuera[i] || (c.lbd > 0 && t.iter().any(|l| self.v(*l) == 1)) {
                self.prueba.borrada(c.id);
                continue;
            }
            let ini = lits.len() as u32;
            for (a, b) in [(0, 1), (1, 0)] {
                self.vigias[(!t[a]).0 as usize].push(Vigia { c: cl.len() as u32, otro: t[b] });
            }
            lits.extend_from_slice(t);
            self.aprendidas += (c.lbd > 0) as usize;
            cl.push(Clau { ini, ..c });
        }
        self.lits = lits;
        self.cl = cl;
        self.tope_aprendidas = self.aprendidas.max(self.tope_aprendidas * 11 / 10) + 2000;
    }

    /// Busca una solución en la que se cumplan `sup`.
    pub fn resolver(&mut self, sup: &[Lit], max_conflictos: u64, plazo: Instant) -> Result<Res, Fallo> {
        let r = self.buscar(sup, max_conflictos, plazo);
        if r == Ok(Res::Sat) {
            for l in &self.pista {
                self.fase[l.var()] = !l.neg();
            }
        }
        self.volver(0);
        r
    }
    fn buscar(&mut self, sup: &[Lit], max: u64, plazo: Instant) -> Result<Res, Fallo> {
        self.volver(0);
        let fin = self.conflictos.saturating_add(max);
        let (mut rapida, mut lenta, mut desde) = (0f64, 0f64, 0u32);
        let mut vueltas = 0u32;
        loop {
            vueltas = vueltas.wrapping_add(1);
            if vueltas.is_multiple_of(512) && Instant::now() >= plazo {
                return Err(Fallo::Limite);
            }
            if let Some(c) = self.propagar() {
                self.conflictos += 1;
                desde += 1;
                if self.niveles.is_empty() {
                    return Err(Fallo::Interno("circuito contradictorio"));
                }
                let (cl, nivel, lbd) = self.analizar(c);
                let id = self.registrar(&cl, c)?;
                self.volver(nivel);
                rapida += (lbd as f64 - rapida) / 32.0;
                lenta += (lbd as f64 - lenta) / 4096f64.min(self.conflictos as f64 + 1.0);
                self.inc /= 0.95;
                if cl.len() == 1 {
                    self.unidad[cl[0].var()] = id;
                    self.asignar(cl[0], NADA);
                } else {
                    let k = self.cl.len() as u32;
                    self.vigias[(!cl[0]).0 as usize].push(Vigia { c: k, otro: cl[1] });
                    self.vigias[(!cl[1]).0 as usize].push(Vigia { c: k, otro: cl[0] });
                    self.cl.push(Clau { ini: self.lits.len() as u32, n: cl.len() as u32, id, lbd });
                    self.aprendidas += 1;
                    self.lits.extend(&cl);
                    self.asignar(cl[0], k);
                }
                if self.conflictos >= fin {
                    return Err(Fallo::Limite);
                }
                continue;
            }
            if self.niveles.is_empty() {
                self.fijar_unidades()?;
                if self.aprendidas > self.tope_aprendidas {
                    self.podar();
                }
            } else if desde > 50 && rapida > 1.2 * lenta || self.aprendidas > self.tope_aprendidas {
                desde = 0;
                rapida = lenta;
                self.volver(0);
                continue;
            }
            // Una suposición por nivel; después, la variable más activa.
            let mut sig = None;
            while let Some(&s) = sup.get(self.niveles.len()) {
                match self.v(s) {
                    1 => self.niveles.push(self.pista.len()),
                    2 => return self.fallida(s, sup),
                    _ => {
                        sig = Some(s);
                        break;
                    }
                }
            }
            let l = match sig {
                Some(s) => s,
                None => loop {
                    match self.sacar() {
                        None => return Ok(Res::Sat),
                        Some(v) if self.val[v as usize] == 0 => break Lit(2 * v + !self.fase[v as usize] as u32),
                        _ => {}
                    }
                },
            };
            self.niveles.push(self.pista.len());
            self.asignar(l, NADA);
        }
    }
    /// La suposición `s` resulta falsa: registra qué suposiciones son incompatibles.
    fn fallida(&mut self, s: Lit, sup: &[Lit]) -> Result<Res, Fallo> {
        if self.nivel[s.var()] == 0 {
            return Ok(Res::Insat(vec![!s]));
        }
        let r = self.razon[s.var()];
        if r == NADA {
            return Err(Fallo::Interno("suposiciones contradictorias"));
        }
        let mut cl = vec![!s];
        let mut pila = vec![s.var()];
        let mut vistas = vec![s.var()];
        self.marca[s.var()] = 1;
        while let Some(v) = pila.pop() {
            let r = self.razon[v];
            if r == NADA {
                // Decisión: tiene que ser una suposición.
                let l = Lit(2 * v as u32 + (self.val[v] == 2) as u32);
                debug_assert!(sup.contains(&l));
                cl.push(!l);
                continue;
            }
            for q in self.cl[r as usize].ini..self.cl[r as usize].ini + self.cl[r as usize].n {
                let y = self.lits[q as usize].var();
                if self.marca[y] == 0 && self.nivel[y] > 0 {
                    self.marca[y] = 1;
                    vistas.push(y);
                    pila.push(y);
                }
            }
        }
        for v in vistas {
            self.marca[v] = 0;
        }
        let id = self.registrar(&cl, r)?;
        self.volver(0);
        // Las muy largas quedan en la prueba, pero no ayudan a buscar.
        if cl.len() <= 30 {
            self.poner(cl.clone(), id, if cl.len() > 2 { cl.len() as u32 } else { 0 })?;
        }
        Ok(Res::Insat(cl))
    }
}
