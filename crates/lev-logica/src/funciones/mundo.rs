//! Estados, direcciones y memoria simbólica, comunes a los dos lados.
use super::*;

impl Mundo<'_> {
    pub(super) fn k(&mut self, v: u64, w: u8) -> Id {
        self.g.k(v, w)
    }
    pub(super) fn bin(&mut self, op: B, a: Id, b: Id) -> Id {
        simple::bin(&mut self.g, op, a, b)
    }
    pub(super) fn un(&mut self, op: U, a: Id, w: u8) -> Id {
        if matches!(op, U::Zext | U::Sext | U::Trunc) && self.g.w(a) == w {
            return a;
        }
        simple::un(&mut self.g, op, a, w)
    }
    pub(super) fn si(&mut self, c: Id, a: Id, b: Id) -> Id {
        match self.g.constante(c) {
            Some(0) => b,
            Some(_) => a,
            None if a == b => a,
            None => simple::si(&mut self.g, c, a, b),
        }
    }
    pub(super) fn no(&mut self, a: Id) -> Id {
        self.un(U::Not, a, 1)
    }
    /// Amplía con ceros o recorta.
    pub(super) fn ajusta(&mut self, a: Id, w: u8) -> Id {
        self.un(if self.g.w(a) < w { U::Zext } else { U::Trunc }, a, w)
    }
    pub(super) fn todas(&mut self, v: impl IntoIterator<Item = Id>) -> Id {
        let u = self.k(1, 1);
        v.into_iter().fold(u, |a, b| self.bin(B::And, a, b))
    }
    pub(super) fn alguna(&mut self, v: &[Guarda]) -> Id {
        let mut r = self.k(0, 1);
        for g in v {
            let x = self.todas(g.iter().copied());
            r = self.bin(B::Or, r, x);
        }
        r
    }
    pub(super) fn cabe(&self) -> R<()> {
        if self.g.tam() > self.esf.nodos || self.lado.iter().any(|l| l.escr.len() + l.lect.len() > MAX_ACCESOS) { Err("fórmulas demasiado grandes".into()) } else { Ok(()) }
    }

    /// Demuestra `a == b` por casos o por congruencia. Solo si el motor no pudo de una vez: pierde contexto, así
    /// que un «no» no dice nada. `sup` es una condición que se puede dar por cierta.
    pub(super) fn por_partes(&mut self, a: Id, b: Id, sup: Option<Id>, quedan: &mut u32) -> bool {
        // Primero, cada rama de la elección más externa por separado.
        if let Some(c) = [a, b].into_iter().find_map(|x| self.eleccion(x)) {
            let nc = self.no(c);
            return [(c, 1), (nc, 0)].into_iter().all(|(s, v)| {
                let (x, y) = (self.sabiendo(a, c, v), self.sabiendo(b, c, v));
                let s = sup.map_or(s, |z| self.bin(B::And, z, s));
                self.parte(x, y, Some(s), quedan)
            });
        }
        let pares: Vec<Vec<(Id, Id)>> = match (self.g.n(a), self.g.n(b)) {
            (Nodo::Un(o, x), Nodo::Un(p, y)) if o == p && self.g.w(x) == self.g.w(y) => vec![vec![(x, y)]],
            (Nodo::Bin(o, x, y), Nodo::Bin(p, z, t)) if o == p && self.g.w(x) == self.g.w(z) && self.g.w(y) == self.g.w(t) => {
                let conmuta = matches!(o, B::Add | B::Mul | B::And | B::Or | B::Xor | B::Eq);
                if conmuta && self.g.w(x) == self.g.w(t) { vec![vec![(x, z), (y, t)], vec![(x, t), (y, z)]] } else { vec![vec![(x, z), (y, t)]] }
            }
            _ => vec![],
        };
        pares.into_iter().any(|v| v.into_iter().all(|(x, y)| self.parte(x, y, sup, quedan)))
    }
    pub(super) fn parte(&mut self, x: Id, y: Id, sup: Option<Id>, quedan: &mut u32) -> bool {
        if x == y {
            return true;
        }
        if *quedan == 0 || self.queda == 0 || self.g.tam() > 2 * self.esf.nodos {
            return false;
        }
        *quedan -= 1;
        match demostrar_hasta(&self.g, x, y, sup.as_slice(), &self.efectos, self.esf.conflictos / 10, &mut self.queda) {
            Ok(Veredicto::Demostrado) => true,
            Ok(Veredicto::SinDecidir(_)) => self.por_partes(x, y, sup, quedan),
            _ => false,
        }
    }
    /// Condición de la primera elección que se encuentra bajando por anchura unos pocos nodos.
    pub(super) fn eleccion(&self, i: Id) -> Option<Id> {
        let (mut cola, mut k) = (vec![i], 0);
        while k < cola.len() && k < 64 {
            if let Nodo::Si(c, ..) = self.g.n(cola[k]) {
                return Some(c);
            }
            for h in lev_nucleo::func::hijos(self.g.n(cola[k])) {
                if !cola.contains(&h) {
                    cola.push(h);
                }
            }
            k += 1;
        }
        None
    }
    /// `i` cuando la condición `c` vale `v`.
    pub(super) fn sabiendo(&mut self, i: Id, c: Id, v: u64) -> Id {
        let kv = self.k(v, 1);
        self.sustituye(i, [(c, kv)].into_iter().collect())
    }
    pub(super) fn sustituye(&mut self, i: Id, mut hecho: FxHashMap<Id, Id>) -> Id {
        let mut pila = vec![i];
        while let Some(&x) = pila.last() {
            if hecho.contains_key(&x) {
                pila.pop();
                continue;
            }
            let n = self.g.n(x);
            let faltan: Vec<Id> = lev_nucleo::func::hijos(n).into_iter().filter(|h| !hecho.contains_key(h)).collect();
            if !faltan.is_empty() {
                pila.extend(faltan);
                continue;
            }
            let r = match n {
                Nodo::Un(o, a) => self.un(o, hecho[&a], self.g.w(x)),
                Nodo::Bin(o, a, b) => self.bin(o, hecho[&a], hecho[&b]),
                Nodo::Si(c, a, b) => self.si(hecho[&c], hecho[&a], hecho[&b]),
                _ => x,
            };
            hecho.insert(x, r);
        }
        hecho[&i]
    }

    // ---- Estados ----

    /// Estado si se cumple `c`; `None` si es imposible.
    pub(super) fn con<K: Clave>(&mut self, e: &Est<K>, c: Id) -> Option<Est<K>> {
        let n = self.no(c);
        if self.g.constante(c) == Some(0) || e.guarda.contains(&n) {
            return None;
        }
        let mut e = e.clone();
        if self.g.constante(c).is_none() {
            e.guarda.insert(c);
        }
        Some(e)
    }
    /// Une dos caminos que se excluyen. Lo que solo existe en uno queda sin valor conocido en el otro.
    pub(super) fn junta<K: Clave>(&mut self, a: Option<Est<K>>, b: Option<Est<K>>) -> Option<Est<K>> {
        let (a, b) = match (a, b) {
            (Some(a), Some(b)) => (a, b),
            (a, b) => return a.or(b),
        };
        let comun: Guarda = a.guarda.intersection(&b.guarda).copied().collect();
        let (sa, sb): (Vec<Id>, Vec<Id>) = (a.guarda.difference(&comun).copied().collect(), b.guarda.difference(&comun).copied().collect());
        let (ca, cb) = (self.todas(sa.iter().copied()), self.todas(sb.iter().copied()));
        let mut guarda = comun;
        let contraria = self.no(cb);
        if contraria != ca {
            let o = self.bin(B::Or, ca, cb);
            if self.g.constante(o).is_none() {
                guarda.insert(o);
            }
        }
        let mut v = BTreeMap::new();
        for k in a.v.keys().chain(b.v.keys()) {
            if v.contains_key(k) {
                continue;
            }
            let (x, y) = (a.v.get(k).copied(), b.v.get(k).copied());
            let t = x.or(y).map_or(Ty::N(64), |x| x.1);
            let x = x.map_or_else(|| k.falta(&mut self.g, t.bits()), |x| x.0);
            let y = y.map_or_else(|| k.falta(&mut self.g, t.bits()), |y| y.0);
            v.insert(k.clone(), (self.si(ca, x, y), t));
        }
        let mem: BTreeSet<usize> = a.mem.into_iter().chain(b.mem).collect();
        let suc = a.suc.union(&b.suc).copied().collect();
        Some(Est { guarda, v, mem: mem.into_iter().collect(), suc })
    }

    // ---- Direcciones y memoria ----

    pub(super) fn atomo(&mut self, i: Id) -> Id {
        if !self.unir {
            return i;
        }
        if let Some(c) = self.canon.get(&i) {
            return *c;
        }
        let hoja = |m: &Self, i| matches!(m.g.n(i), Nodo::Reg(_) | Nodo::Tmp(_) | Nodo::Indef(_));
        let (h, mut c) = (hoja(self, i), i);
        for a in self.atomos.iter().rev().take(24) {
            if !(h && hoja(self, *a)) && matches!(demostrar_hasta(&self.g, i, *a, &[], &self.efectos, 200, &mut self.queda), Ok(Veredicto::Demostrado)) {
                c = *a;
                break;
            }
        }
        if c == i {
            self.atomos.push(i);
        }
        self.canon.insert(i, c);
        c
    }
    pub(super) fn dir(&mut self, i: Id) -> Dir {
        let (mut m, mut off): (BTreeMap<Id, u64>, u64) = (BTreeMap::new(), 0);
        let mut pila = vec![(i, 1u64)];
        let mut pasos = 0;
        while let Some((i, k)) = pila.pop() {
            pasos += 1;
            let kte = |x: Id| self.g.constante(x);
            match self.g.n(i) {
                Nodo::Const(c) => off = off.wrapping_add(c.wrapping_mul(k)),
                Nodo::Bin(B::Add, a, b) if pasos < 200 => pila.extend([(a, k), (b, k)]),
                Nodo::Bin(B::Sub, a, b) if pasos < 200 => pila.extend([(a, k), (b, k.wrapping_neg())]),
                Nodo::Un(U::Neg, a) => pila.push((a, k.wrapping_neg())),
                Nodo::Bin(B::Mul, a, b) if kte(b).is_some() => pila.push((a, k.wrapping_mul(kte(b).unwrap_or(1)))),
                Nodo::Bin(B::Shl, a, b) if kte(b).is_some_and(|b| b < 64) => pila.push((a, k << kte(b).unwrap_or(0))),
                _ => {
                    let c = m.entry(i).or_insert(0);
                    *c = c.wrapping_add(k);
                }
            }
        }
        let mut n: BTreeMap<Id, u64> = BTreeMap::new();
        for (i, k) in m {
            let c = n.entry(self.atomo(i)).or_insert(0);
            *c = c.wrapping_add(k);
        }
        let m = n;
        Dir { base: m.into_iter().filter(|x| x.1 != 0).collect(), off }
    }
    /// `a - b`, sin lo que tengan en común.
    pub(super) fn distancia(&mut self, a: &Dir, b: &Dir) -> Id {
        let mut m: BTreeMap<Id, u64> = a.base.iter().copied().collect();
        for (i, k) in &b.base {
            let c = m.entry(*i).or_insert(0);
            *c = c.wrapping_sub(*k);
        }
        let mut r = self.k(0, 64);
        for (i, k) in m {
            if k != 0 {
                let k = self.k(k, 64);
                let t = self.bin(B::Mul, i, k);
                r = self.bin(B::Add, r, t);
            }
        }
        let k = self.k(a.off.wrapping_sub(b.off), 64);
        self.bin(B::Add, r, k)
    }
    pub(super) fn toca_pila(&mut self, i: Id) -> u8 {
        let mut pend = vec![i];
        while let Some(&x) = pend.last() {
            if self.pila.contains_key(&x) {
                pend.pop();
                continue;
            }
            let mut h = lev_nucleo::func::hijos(self.g.n(x));
            let mut propio = 0;
            match self.g.n(x) {
                Nodo::Reg(r) if r == self.conv.sp => propio = 1,
                Nodo::Indef(_) => propio = 2,
                Nodo::Tmp(t) => h.extend(self.cocientes.get(&t).into_iter().flatten()),
                _ => {}
            }
            let faltan: Vec<Id> = h.iter().copied().filter(|h| !self.pila.contains_key(h)).collect();
            if !faltan.is_empty() {
                pend.extend(faltan);
                continue;
            }
            let v = h.iter().fold(propio, |v, h| v | self.pila[h]);
            self.pila.insert(x, v);
            pend.pop();
        }
        self.pila[&i]
    }
    pub(super) fn zona(&mut self, d: &Dir, bytes: u64) -> Zona {
        let rsp = self.g.reg(self.conv.sp);
        if d.base == [(rsp, 1)] {
            let o = d.off as i64;
            if o >= -MARCO && o + bytes as i64 <= self.techo {
                return Zona::Propia(o);
            }
        }
        match d.base.iter().fold(0, |x, b| x | self.toca_pila(b.0)) {
            0 => Zona::Ajena,
            DUDOSO => Zona::Dudosa,
            _ => Zona::Mixta,
        }
    }
    /// Byte del marco que el C no guarda en `marco`: lo lleva en una variable, o no existe para él.
    pub(super) fn oculto(&self, o: i64) -> bool {
        self.marco.is_none_or(|(ini, tam)| o < ini || o >= ini + tam as i64) || self.promo.contains(&o)
    }
    /// ¿Se sabe que no se tocan? Marco propio y punteros recibidos son zonas aparte por hipótesis.
    pub(super) fn aparte(&mut self, l: usize, a: &Dir, na: u64, b: &Dir, nb: u64) -> bool {
        if a.base == b.base {
            let d = a.off.wrapping_sub(b.off);
            return d >= nb && d.wrapping_neg() >= na;
        }
        match (self.zona(a, na), self.zona(b, nb)) {
            (Zona::Propia(_) | Zona::Mixta, Zona::Ajena) | (Zona::Ajena, Zona::Propia(_) | Zona::Mixta) => true,
            // Lo que devuelve una llamada solo puede apuntar a la parte del marco que se le entregó.
            (Zona::Propia(o), Zona::Dudosa) => l == ORIG && (o..o + na as i64).all(|o| self.oculto(o)),
            (Zona::Dudosa, Zona::Propia(o)) => l == ORIG && (o..o + nb as i64).all(|o| self.oculto(o)),
            _ => false,
        }
    }
    pub(super) fn inicial(&mut self, l: usize, d: &Dir) -> Id {
        if d.base.is_empty() {
            if let Some(v) = self.e.constante(d.off, 8) {
                return self.k(v, 8);
            }
        }
        // Lo que hubiera en el marco sin iniciar no tiene por qué ser lo mismo en los dos lados.
        let sin_iniciar = matches!(self.zona(d, 1), Zona::Propia(..0) | Zona::Mixta);
        self.byte(d, if sin_iniciar { 1 + l } else { 0 }, if sin_iniciar { BASURA } else { 0 })
    }
    /// Símbolo del byte `d` en una época de la memoria.
    fn byte(&mut self, d: &Dir, epoca: usize, bits: u8) -> Id {
        let clave = (d.clone(), epoca);
        if let Some(b) = self.bytes.get(&clave) {
            return *b;
        }
        let b = self.g.tmp(8).1;
        self.pila.insert(b, bits);
        if epoca == 1 + COPIA {
            self.gemelas.insert(b, d.clone());
        }
        self.bytes.insert(clave, b);
        b
    }
    /// Qué encuentra un acceso en `d` al retroceder hasta el suceso `s`.
    fn capa(&mut self, l: usize, s: usize, d: &Dir, n: u64) -> Capa {
        let z = self.zona(d, n);
        let (ajena, marco, muerto) = { let s = &self.suc[s]; (s.ajena, s.marco, s.muerto) };
        let si = |c: bool| if c { Capa::Comun } else { Capa::Pasa };
        match z {
            Zona::Ajena if d.base.is_empty() && self.e.constante(d.off, 8 * n as u8).is_some() => Capa::Pasa,
            Zona::Ajena => si(ajena),
            Zona::Dudosa => si(ajena || marco),
            Zona::Mixta if l == ORIG && self.marco.is_some_and(|m| m.0 < muerto) => Capa::Basura,
            Zona::Mixta => si(marco),
            Zona::Propia(_) if l == COPIA => si(marco),
            Zona::Propia(o) => {
                let mut v = (o..o + n as i64).map(|o| if o < muerto { Capa::Basura } else { si(marco && !self.oculto(o)) });
                let x = v.next().unwrap_or(Capa::Pasa);
                if v.all(|y| y == x) { x } else { Capa::Parte }
            }
        }
    }
    /// Valor de `n` bytes tras las escrituras de `mem`.
    pub(super) fn valor(&mut self, l: usize, mem: &[usize], guarda: &Guarda, d: &Dir, n: u64) -> R<Id> {
        self.cabe()?;
        let w = 8 * n as u8;
        // De la más reciente a la más antigua: (condición, valor) hasta dar con una segura.
        let mut capas: Vec<(Id, Id)> = vec![];
        let mut fondo = None;
        for &k in mem.iter().rev() {
            let e = self.lado[l].escr[k].clone();
            let segura = e.guarda.is_subset(guarda);
            if let Some(s) = e.capa {
                let que = self.capa(l, s, d, n);
                let (epoca, bits) = match que {
                    Capa::Pasa => continue,
                    Capa::Parte => return self.por_bytes(l, mem, guarda, d, n),
                    Capa::Comun => (3 + 2 * s, if self.hip.escapa { DUDOSO } else { 0 }),
                    Capa::Basura => (4 + 2 * s, BASURA),
                };
                let v: Vec<Id> = (0..n).map(|j| self.byte(&d.mas(j), epoca, bits)).collect();
                let x = self.pega(&v);
                if segura {
                    fondo = Some(x);
                    break;
                }
                let faltan: Vec<Id> = e.guarda.difference(guarda).copied().collect();
                let c = self.todas(faltan);
                capas.push((c, x));
                continue;
            }
            if self.aparte(l, d, n, &e.dir, e.bytes) {
                continue;
            }
            let faltan: Vec<Id> = e.guarda.difference(guarda).copied().collect();
            let c = self.todas(faltan);
            if e.dir.base == d.base {
                let dentro = d.off.wrapping_sub(e.dir.off);
                if dentro < e.bytes && dentro + n <= e.bytes {
                    let ke = self.k(8 * dentro, 8 * e.bytes as u8);
                    let x = self.bin(B::Shr, e.val, ke);
                    let x = self.un(U::Trunc, x, w);
                    if segura {
                        fondo = Some(x);
                        break;
                    }
                    capas.push((c, x));
                    continue;
                }
            }
            if n > 1 {
                return self.por_bytes(l, mem, guarda, d, n);
            }
            // Un byte frente a una escritura que quizá lo toque.
            let resta = self.distancia(d, &e.dir);
            let kn = self.k(e.bytes, 64);
            let toca = self.bin(B::Ult, resta, kn);
            let v = self.ajusta(e.val, 64);
            let tres = self.k(3, 64);
            let bits = self.bin(B::Shl, resta, tres);
            let x = self.bin(B::Shr, v, bits);
            let x = self.un(U::Trunc, x, 8);
            let c = self.bin(B::And, c, toca);
            capas.push((c, x));
        }
        let mut r = match fondo {
            Some(x) => x,
            None if n == 1 => self.inicial(l, d),
            None => {
                if capas.is_empty() {
                    if let Some(v) = if d.base.is_empty() { self.e.constante(d.off, w) } else { None } {
                        return Ok(self.k(v, w));
                    }
                }
                let v: Vec<Id> = (0..n).map(|j| self.inicial(l, &d.mas(j))).collect();
                self.pega(&v)
            }
        };
        for (c, x) in capas.into_iter().rev() {
            r = self.si(c, x, r);
        }
        Ok(r)
    }
    pub(super) fn por_bytes(&mut self, l: usize, mem: &[usize], guarda: &Guarda, d: &Dir, n: u64) -> R<Id> {
        let mut v = vec![];
        for j in 0..n {
            v.push(self.valor(l, mem, guarda, &d.mas(j), 1)?);
        }
        Ok(self.pega(&v))
    }
    /// Une bytes, el primero el más bajo.
    pub(super) fn pega(&mut self, v: &[Id]) -> Id {
        let w = 8 * v.len() as u8;
        let mut r = self.ajusta(v[0], w);
        for (j, b) in v.iter().enumerate().skip(1) {
            let b = self.ajusta(*b, w);
            let kj = self.k(8 * j as u64, w);
            let b = self.bin(B::Shl, b, kj);
            r = self.bin(B::Or, r, b);
        }
        r
    }
    pub(super) fn leer<K: Clave>(&mut self, l: usize, e: &Est<K>, id: Id, w: u8) -> R<Id> {
        if w % 8 != 0 || self.g.w(id) != 64 {
            return Err("acceso a memoria de un tamaño extraño".into());
        }
        let (d, n) = (self.dir(id), w as u64 / 8);
        self.en_marco(l, &e.guarda, &d, n)?;
        let val = self.valor(l, &e.mem, &e.guarda, &d, n)?;
        self.lado[l].lect.push(Acceso { guarda: e.guarda.clone(), dir: d, bytes: n, val, capa: None, suc: e.suc.clone() });
        Ok(val)
    }
    pub(super) fn escribir<K: Clave>(&mut self, l: usize, e: &mut Est<K>, id: Id, val: Id) -> R<()> {
        let w = self.g.w(val);
        if w % 8 != 0 || self.g.w(id) != 64 {
            return Err("acceso a memoria de un tamaño extraño".into());
        }
        let dir = self.dir(id);
        self.en_marco(l, &e.guarda, &dir, w as u64 / 8)?;
        let n = w as u64 / 8;
        self.anota_escritura(l, &dir, n, val)?;
        e.mem.push(self.lado[l].escr.len());
        self.lado[l].escr.push(Acceso { guarda: e.guarda.clone(), dir, bytes: n, val, capa: None, suc: e.suc.clone() });
        self.cabe()
    }
    /// Exige que un acceso a la pila caiga donde debe: en el marco propio y, en el C, dentro de su matriz.
    pub(super) fn en_marco(&mut self, l: usize, guarda: &Guarda, d: &Dir, n: u64) -> R<()> {
        let z = self.zona(d, n);
        let (ini, tam) = match (l, z) {
            (_, Zona::Ajena | Zona::Dudosa) | (ORIG, Zona::Propia(_)) => return Ok(()),
            (COPIA, _) => self.marco.ok_or("el C usa la pila sin tener marco")?,
            // Llamadas y bucles tratan aparte lo que el C lleva en variables: un índice no puede llegar a ello.
            _ if self.hay_sucesos => {
                let m = self.marco.ok_or("recorre la pila y el C no tiene marco")?;
                if self.promo.range(m.0..m.0 + m.1 as i64).next().is_some() {
                    return Err("recorre una matriz de la pila mezclada con variables".into());
                }
                m
            }
            _ => (-MARCO, MARCO as u64),
        };
        if tam < n || ini < -MARCO || ini + tam as i64 > 0 {
            return Err("marco de una forma que aún no se trata".into());
        }
        let rsp = self.g.reg(self.conv.sp);
        let dist = self.distancia(d, &Dir { base: vec![(rsp, 1)], off: ini as u64 });
        let tope = self.k(tam - n + 1, 64);
        let c = self.bin(B::Ult, dist, tope);
        self.pide(guarda, c, "acceso a la pila fuera del marco");
        Ok(())
    }
    /// Apunta en los bucles abiertos qué memoria cambia, y si un puntero a la pila queda al alcance de otros.
    fn anota_escritura(&mut self, l: usize, d: &Dir, n: u64, val: Id) -> R<()> {
        let z = self.zona(d, n);
        match z {
            Zona::Ajena | Zona::Dudosa => self.marca(|b| b.ajena = true),
            Zona::Propia(o) if l == ORIG => {
                let (oc, vi): (Vec<i64>, Vec<i64>) = (o..o + n as i64).partition(|o| self.oculto(*o));
                if !vi.is_empty() {
                    self.marca(|b| b.marco = true);
                }
                if oc.len() as u64 == n {
                    self.marca(|b| { b.ranuras.insert((o, n as u8)); });
                } else {
                    self.marca(|b| b.ranuras.extend(oc.iter().map(|o| (*o, 1))));
                }
            }
            _ => self.marca(|b| b.marco = true),
        }
        let al_alcance = match z {
            Zona::Ajena | Zona::Dudosa => true,
            Zona::Mixta => self.hip.escapa,
            Zona::Propia(o) => self.hip.escapa && (l == COPIA || !self.oculto(o)),
        };
        if al_alcance { self.escapa(val) } else { Ok(()) }
    }
    /// Cambia las hipótesis de los bucles abiertos; si alguna crece, hay que empezar otra vez.
    pub(super) fn marca(&mut self, f: impl Fn(&mut HipBucle)) {
        let escapa = self.hip.escapa;
        for h in &self.dentro {
            let b = self.hip.bucles.entry(*h).or_default();
            let antes = (b.ajena, b.marco, b.muerto, b.ranuras.len());
            f(b);
            b.marco |= escapa && b.ajena;
            self.rehacer |= antes != (b.ajena, b.marco, b.muerto, b.ranuras.len());
        }
    }
    /// `v` queda al alcance de otras funciones: si apunta al marco propio, se anota desde dónde.
    pub(super) fn escapa(&mut self, v: Id) -> R<()> {
        if self.toca_pila(v) & PILA == 0 {
            return Ok(());
        }
        if self.marco.is_none() {
            return Err("entrega la dirección de una variable y el C no tiene marco".into());
        }
        if !self.hip.escapa {
            self.hip.escapa = true;
            self.rehacer = true;
        }
        let ini = self.marco.map_or(0, |m| m.0);
        let mut pend = vec![v];
        let mut vistos = FxHashSet::default();
        while let Some(x) = pend.pop() {
            if !vistos.insert(x) || self.toca_pila(x) & PILA == 0 {
                continue;
            }
            if let Nodo::Si(_, a, b) = self.g.n(x) {
                pend.extend([a, b]);
                continue;
            }
            if self.g.w(x) != 64 {
                return Err("entrega un valor que depende de dónde está la pila".into());
            }
            let d = self.dir(x);
            let rsp = self.g.reg(self.conv.sp);
            // Un puntero, no una cuenta hecha con él: la pila entra una sola vez.
            if d.base.iter().any(|b| if b.0 == rsp { b.1 != 1 } else { self.toca_pila(b.0) & PILA != 0 }) || !d.base.iter().any(|b| b.0 == rsp) {
                return Err("entrega un valor que depende de dónde está la pila".into());
            }
            let o = if d.base.len() == 1 { d.off as i64 } else { ini };
            self.desde = self.desde.min(o);
        }
        Ok(())
    }
    /// Exige que `a` y `b` coincidan siempre que se llegue a `guarda`.
    pub(super) fn igual(&mut self, guarda: &Guarda, a: Id, b: Id, que: &'static str) {
        if a == b {
            return self.iguales.push((que, a, b));
        }
        let en = self.todas(guarda.iter().copied());
        let cero = self.k(0, self.g.w(a));
        let (a, b) = (self.si(en, a, cero), self.si(en, b, cero));
        self.iguales.push((que, a, b));
    }
    /// ¿Se contradicen a simple vista dos condiciones?
    pub(super) fn ajenas(&mut self, a: &Guarda, b: &Guarda) -> bool {
        a.iter().any(|x| { let n = self.no(*x); b.contains(&n) })
    }
    /// En el punto al que llegan los dos con esas escrituras, la memoria que otros pueden ver es la misma. Con
    /// `marco`, también la parte del marco que el C guarda en memoria.
    pub(super) fn compara(&mut self, mem: [&[usize]; 2], en: &Guarda, marco: bool, muerto: i64, que: &'static str) -> R<()> {
        // Lo anterior a un suceso común que ya lo cambió todo se comparó entonces.
        let corte = |m: &Self, l: usize, s: Option<usize>| mem[l].iter().rposition(|k| {
            let x = &m.lado[l].escr[*k];
            x.capa.is_some_and(|c| s.is_none_or(|s| s == c) && m.suc[c].ajena && (!marco || m.suc[c].marco)) && x.guarda.is_subset(en)
        });
        let ini = corte(self, COPIA, None).and_then(|c| {
            let s = self.lado[COPIA].escr[mem[COPIA][c]].capa;
            // Tiene que ser lo último seguro también en el otro lado.
            let o = corte(self, ORIG, None).filter(|o| self.lado[ORIG].escr[mem[ORIG][*o]].capa == s)?;
            Some([o + 1, c + 1])
        }).unwrap_or([0, 0]);
        let mut vistos = FxHashSet::default();
        for l in [ORIG, COPIA] {
            for k in &mem[l][ini[l]..] {
                let x = self.lado[l].escr[*k].clone();
                if x.capa.is_some() {
                    continue;
                }
                let g: Guarda = x.guarda.union(en).copied().collect();
                if self.ajenas(&g, &g) {
                    continue;
                }
                let sitios = match self.zona(&x.dir, x.bytes) {
                    Zona::Ajena | Zona::Dudosa => vec![(x.dir.clone(), x.bytes)],
                    _ if !marco => continue,
                    Zona::Propia(o) if l == ORIG => {
                        let ve = |m: &Self, o: i64| o >= muerto && !m.oculto(o);
                        if (0..x.bytes as i64).all(|j| ve(self, o + j)) { vec![(x.dir.clone(), x.bytes)] } else {
                            (0..x.bytes).filter(|j| ve(self, o + *j as i64)).map(|j| (x.dir.mas(j), 1)).collect()
                        }
                    }
                    _ => vec![(x.dir.clone(), x.bytes)],
                };
                for (d, n) in sitios {
                    if !vistos.insert((d.clone(), n, g.clone())) {
                        continue;
                    }
                    let a = self.valor(ORIG, mem[ORIG], &g, &d, n)?;
                    let b = self.valor(COPIA, mem[COPIA], &g, &d, n)?;
                    let b = if marco { self.sin_gemelas(b) } else { b };
                    self.igual(&g, a, b, que);
                    self.cabe()?;
                }
            }
        }
        Ok(())
    }
    /// Lo que nadie ha escrito en el marco es basura en los dos lados: al comparar, la misma.
    fn sin_gemelas(&mut self, i: Id) -> Id {
        if self.toca_pila(i) & BASURA == 0 {
            return i;
        }
        let (mut pend, mut hojas, mut vistos) = (vec![i], vec![], FxHashSet::default());
        while let Some(x) = pend.pop() {
            if vistos.insert(x) {
                if self.gemelas.contains_key(&x) { hojas.push(x) }
                pend.extend(lev_nucleo::func::hijos(self.g.n(x)));
            }
        }
        let cambia: FxHashMap<Id, Id> = hojas.into_iter().map(|x| { let d = self.gemelas[&x].clone(); (x, self.inicial(ORIG, &d)) }).collect();
        if cambia.is_empty() { i } else { self.sustituye(i, cambia) }
    }
    /// Bits a partir de los cuales un valor es cero, por su forma.
    pub(super) fn anchura(&self, i: Id, hondo: u8) -> u8 {
        let w = self.g.w(i);
        if hondo == 0 {
            return w;
        }
        let de = |x| self.anchura(x, hondo - 1);
        match self.g.n(i) {
            Nodo::Const(k) => 64 - k.leading_zeros() as u8,
            Nodo::Un(U::Zext | U::Trunc, a) => de(a).min(w),
            Nodo::Bin(B::And, a, b) => de(a).min(de(b)),
            Nodo::Bin(B::Or | B::Xor, a, b) => de(a).max(de(b)),
            Nodo::Bin(B::Shr, a, k) => self.g.constante(k).map_or(w, |k| de(a).saturating_sub(k.min(64) as u8)),
            Nodo::Bin(B::Eq | B::Ult | B::Slt | B::FEq | B::FLt | B::FDesord, ..) => 1,
            Nodo::Si(_, a, b) => de(a).max(de(b)),
            _ => w,
        }
    }
    /// ¿Es la extensión con signo de sus `n` bits bajos?
    pub(super) fn con_signo(&self, i: Id, n: u8, hondo: u8) -> bool {
        if self.anchura(i, hondo) < n {
            return true;
        }
        let w = self.g.w(i);
        match self.g.n(i) {
            Nodo::Const(k) => signo(k, n) as u64 & masc(w) == k,
            Nodo::Un(U::Sext, a) => self.g.w(a) <= n,
            Nodo::Si(_, a, b) if hondo > 0 => self.con_signo(a, n, hondo - 1) && self.con_signo(b, n, hondo - 1),
            _ => false,
        }
    }
    /// Exige que se cumpla `c` siempre que se llegue a `guarda`.
    pub(super) fn pide(&mut self, guarda: &Guarda, c: Id, que: &'static str) {
        let g = self.todas(guarda.iter().copied());
        let n = self.no(g);
        let c = self.bin(B::Or, n, c);
        if self.g.constante(c) != Some(1) {
            self.pedidas.push((que, c));
        }
    }
    /// Cociente y resto. Las demostraciones suponen que ninguna división falla, así que fuera de su camino
    /// se cambian los operandos por otros con los que no puede hacerlo.
    pub(super) fn dividir(&mut self, l: usize, guarda: &Guarda, suc: &BTreeSet<usize>, hi: Id, lo: Id, d: Id, signo: bool) -> (Id, Id) {
        let w = self.g.w(d);
        // Con un divisor constante y un dividendo de una palabra no puede fallar en ningún caso.
        let kw = self.k(w as u64 - 1, w);
        let ext = if signo { self.bin(B::Sar, lo, kw) } else { self.k(0, w) };
        let segura = hi == ext && self.g.constante(d).is_some_and(|d| d != 0 && !(signo && d == masc(w)));
        let c = if segura { self.k(1, 1) } else { self.todas(guarda.iter().copied()) };
        let (cero, uno) = (self.k(0, w), self.k(1, w));
        let (h2, l2, d2) = (self.si(c, hi, cero), self.si(c, lo, cero), self.si(c, d, uno));
        let ((q, iq), (r, ir)) = (self.g.tmp(w), self.g.tmp(w));
        self.efectos.push(Efecto::Dividir { q, r, w, signo, hi: h2, lo: l2, d: d2 });
        self.cocientes.extend([(q, [h2, l2, d2]), (r, [h2, l2, d2])]);
        self.lado[l].divs.push(((hi, lo, d, signo), guarda.clone(), suc.clone(), iq, ir));
        (iq, ir)
    }
}
