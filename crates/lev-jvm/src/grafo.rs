//! Orden, dominadores y fronteras sobre un grafo de sucesores.

pub struct Grafo {
    pub suc: Vec<Vec<usize>>,
    pub pred: Vec<Vec<usize>>,
    /// Posorden inverso de los nodos alcanzables.
    pub rpo: Vec<usize>,
    /// Posición en `rpo`; `usize::MAX` si es inalcanzable.
    pub num: Vec<usize>,
    pub idom: Vec<usize>,
    /// Intervalos de entrada y salida en el árbol de dominadores.
    ent: Vec<usize>,
    sal: Vec<usize>,
}

impl Grafo {
    pub fn nuevo(suc: Vec<Vec<usize>>) -> Grafo {
        let n = suc.len();
        let mut num = vec![usize::MAX; n];
        let mut post = vec![];
        let mut visto = vec![false; n];
        let mut pila = vec![(0usize, 0usize)];
        if n > 0 {
            visto[0] = true;
        }
        while let Some((b, i)) = pila.last_mut() {
            // Los sucesores se visitan al revés para que el orden siga al del código.
            let v = &suc[*b];
            if *i < v.len() {
                let s = v[v.len() - 1 - *i];
                *i += 1;
                if !std::mem::replace(&mut visto[s], true) {
                    pila.push((s, 0));
                }
            } else {
                post.push(*b);
                pila.pop();
            }
        }
        post.reverse();
        let rpo = post;
        for (i, b) in rpo.iter().enumerate() {
            num[*b] = i;
        }
        let mut pred = vec![vec![]; n];
        for &b in &rpo {
            for &s in &suc[b] {
                if !pred[s].contains(&b) {
                    pred[s].push(b);
                }
            }
        }
        // Cooper, Harvey y Kennedy.
        let mut idom = vec![usize::MAX; n];
        if n > 0 {
            idom[0] = 0;
        }
        let mut cambio = true;
        while cambio {
            cambio = false;
            for &b in rpo.iter().skip(1) {
                let mut d = usize::MAX;
                for &p in &pred[b] {
                    if idom[p] == usize::MAX {
                        continue;
                    }
                    d = if d == usize::MAX {
                        p
                    } else {
                        let (mut x, mut y) = (p, d);
                        while x != y {
                            while num[x] > num[y] {
                                x = idom[x];
                            }
                            while num[y] > num[x] {
                                y = idom[y];
                            }
                        }
                        x
                    };
                }
                if idom[b] != d {
                    idom[b] = d;
                    cambio = true;
                }
            }
        }
        let mut hijos = vec![vec![]; n];
        for &b in rpo.iter().skip(1) {
            hijos[idom[b]].push(b);
        }
        let (mut ent, mut sal) = (vec![0; n], vec![0; n]);
        let mut t = 0;
        let mut pila = vec![(0usize, 0usize)];
        while let Some((b, i)) = pila.last_mut() {
            if *i == 0 {
                t += 1;
                if let Some(e) = ent.get_mut(*b) {
                    *e = t;
                }
            }
            match hijos.get(*b).and_then(|h| h.get(*i)) {
                Some(&h) => {
                    *i += 1;
                    pila.push((h, 0));
                }
                None => {
                    if let Some(s) = sal.get_mut(*b) {
                        *s = t;
                    }
                    pila.pop();
                }
            }
        }
        Grafo { suc, pred, rpo, num, idom, ent, sal }
    }
    pub fn domina(&self, a: usize, b: usize) -> bool {
        self.ent[a] <= self.ent[b] && self.ent[b] <= self.sal[a]
    }
    pub fn fronteras(&self) -> Vec<Vec<usize>> {
        let mut df = vec![vec![]; self.suc.len()];
        for &b in &self.rpo {
            for &p in &self.pred[b] {
                let mut r = p;
                while r != self.idom[b] {
                    if df[r].last() == Some(&b) {
                        break;
                    }
                    df[r].push(b);
                    if r == self.idom[r] {
                        break;
                    }
                    r = self.idom[r];
                }
            }
        }
        df
    }
}
