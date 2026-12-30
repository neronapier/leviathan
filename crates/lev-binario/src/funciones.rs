//! Búsqueda de inicios de función: primero lo que declara el formato, después lo que se deduce del código.

use crate::analisis::{Analisis, Contexto, analizar, fundir, parece_inicio, saltar_relleno, tramo};
use crate::carga::Carga;
use crate::modelo::*;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

struct Fun {
    origen: Origen,
    fin: Option<u64>,
    /// Trozo de otra función: cuenta como código ocupado, no como inicio.
    fragmento: bool,
    sospechoso: bool,
    padre: Option<u64>,
    analisis: Option<Analisis>,
    /// Límite con el que se hizo el análisis.
    tope: u64,
}

struct Motor<'a> {
    c: &'a Carga<'a>,
    f: FxHashMap<u64, Fun>,
    ranuras: FxHashMap<u64, bool>,
    no_retornan: FxHashSet<u64>,
    /// Funciones de las que ya se sabe que vuelven; se olvida al repetir su análisis.
    vuelven: FxHashSet<u64>,
    /// Inicios ordenados, válidos mientras no cambie `f`.
    orden: Vec<u64>,
    aterrizajes: Vec<u64>,
    /// Inicios descartados: eran bloques de otra función.
    vetados: FxHashSet<u64>,
    datos_citados: Vec<u64>,
}

const VUELTAS: usize = 64;

pub fn buscar(c: &mut Carga, exhaustivo: bool) {
    let mut aterrizajes = c.bin.aterrizajes.clone();
    aterrizajes.sort_unstable();
    aterrizajes.dedup();
    let externas: FxHashSet<u64> = c.bin.importaciones.iter().filter(|i| no_vuelve(&c.bin, i)).filter_map(|i| i.trampolin).collect();
    let ranuras = c.bin.importaciones.iter().filter_map(|i| Some((i.ranura?, no_vuelve(&c.bin, i)))).collect();
    let datos_citados = if exhaustivo { vec![] } else { crate::analisis::datos_citados(&c.bin, c.got) };
    let mut m = Motor { c, f: FxHashMap::default(), ranuras, no_retornan: externas, vuelven: FxHashSet::default(), orden: vec![], aterrizajes, vetados: FxHashSet::default(), datos_citados };
    m.sembrar();
    // Las ranuras propias solo cuentan para reconocer las entradas de la PLT.
    m.ranuras.extend(m.c.enlazadas.keys().map(|r| (*r, false)));
    let hallados = m.trampolines();
    m.ranuras.retain(|r, _| !m.c.enlazadas.contains_key(r));
    let sin_vuelta: Vec<u64> = hallados.iter().filter(|(_, r)| m.ranuras.get(r) == Some(&true)).map(|t| t.0).collect();
    m.no_retornan.extend(sin_vuelta);
    m.elegir_modo();
    m.llamadas();
    if !exhaustivo {
        m.citas(false);
        m.asentar();
        m.citas(true);
        m.asentar();
        m.colas();
        m.asentar();
        for _ in 0..8 {
            if !m.huecos() {
                break;
            }
            m.asentar();
            m.colas();
            m.asentar();
        }
    }
    m.propagar();
    m.fragmentos();
    let (funciones, fragmentos, thunks) = m.terminar();
    let aterrizajes = m.aterrizajes;
    c.bin.aterrizajes = aterrizajes;
    c.bin.funciones = funciones;
    c.bin.fragmentos = fragmentos;
    // Primero la PLT y después los trampolines sueltos.
    c.bin.enlaces.extend(hallados.iter().filter_map(|(d, r)| Some((*d, *c.enlazadas.get(r)?))));
    c.bin.enlaces.sort_unstable();
    c.bin.enlaces.dedup_by_key(|e| e.0);
    let mut por_ranura: FxHashMap<u64, u64> = FxHashMap::default();
    for (dir, r) in hallados.into_iter().chain(thunks) {
        por_ranura.entry(r).or_insert(dir);
    }
    for i in &mut c.bin.importaciones {
        if i.trampolin.is_none() {
            i.trampolin = i.ranura.and_then(|r| por_ranura.get(&r).copied());
        }
    }
}

fn no_vuelve(bin: &Binario, i: &Importacion) -> bool {
    let p = if matches!(bin.formato, Formato::Pe | Formato::Coff) { crate::prototipos::Plataforma::Windows } else { crate::prototipos::Plataforma::Posix };
    crate::prototipos::no_retorna(&i.original, p)
}

impl Motor<'_> {
    fn contexto(&self) -> Contexto<'_> {
        Contexto { bin: &self.c.bin, got: self.c.got, ranuras: &self.ranuras, no_retornan: &self.no_retornan, datos_citados: &self.datos_citados }
    }

    /// En ARM las claves llevan en el bit 0 si la función es de Thumb.
    fn arm(&self) -> bool {
        self.c.bin.arquitectura == Arquitectura::Arm32
    }
    /// Dirección de los bytes de una función.
    fn bytes(&self, dir: u64) -> u64 {
        if self.arm() { dir & !1 } else { dir }
    }

    fn admisible(&self, dir: u64) -> bool {
        let en = |v: &[(u64, u64)]| v.iter().any(|z| dir >= z.0 && dir < z.1);
        self.c.bin.es_codigo(dir)
            && if self.arm() { dir & 1 == 1 || dir.is_multiple_of(4) } else { dir.is_multiple_of(self.c.bin.arquitectura.alineacion()) }
            && !en(&self.c.trampolines)
            && !en(&self.c.no_codigo)
    }

    fn agregar(&mut self, dir: u64, fin: Option<u64>, origen: Origen) -> bool {
        if let Some(f) = self.f.get_mut(&dir) {
            f.origen = f.origen.min(origen);
            if f.fin.is_none() && fin.is_some() {
                f.fin = fin.map(|z| if self.c.bin.arquitectura == Arquitectura::Arm32 { z & !1 } else { z });
            }
            return false;
        }
        if !self.admisible(dir) || (!origen.es_seguro() && self.vetados.contains(&dir)) {
            return false;
        }
        if self.arm() {
            // En los mismos bytes no hay dos funciones: queda la que tenga mejor aval.
            if self.f.get(&(dir ^ 1)).is_some_and(|f| f.origen <= origen) {
                return false;
            }
            if self.f.remove(&(dir ^ 1)).is_some() {
                // `orden` se rehace solo si cambia el número: aquí una sustituye a otra, en el mismo lugar.
                if let Ok(i) = self.orden.binary_search(&(dir ^ 1)) {
                    self.orden[i] = dir;
                }
            }
        }
        self.f.insert(dir, Fun { origen, fin: fin.map(|z| self.bytes(z)), fragmento: false, sospechoso: false, padre: None, analisis: None, tope: 0 });
        true
    }

    fn sembrar(&mut self) {
        let c = self.c;
        for s in &c.semillas {
            self.agregar(s.dir, s.fin, s.origen);
        }
        for r in &c.rangos {
            self.agregar(r.dir, Some(r.fin), r.origen);
            if let Some(f) = self.f.get_mut(&r.dir) {
                f.sospechoso |= r.sospechoso;
                if r.padre.is_some() && f.origen >= Origen::Pdata {
                    f.fragmento = true;
                    f.padre = r.padre;
                }
            }
        }
        for t in &c.fragmentos {
            if self.f.get(&t.dir).is_none_or(|f| f.origen > Origen::Simbolo) {
                self.agregar(t.dir, t.fin, Origen::Simbolo);
                if let Some(f) = self.f.get_mut(&t.dir) {
                    f.fragmento = true;
                    f.padre = f.padre.or(t.padre);
                }
            }
        }
    }

    /// Inicios de los que falta el modo: vale aquel en que el código es coherente y, si lo es en los dos, el más común.
    fn elegir_modo(&mut self) {
        let dudosos: Vec<u64> = self.c.sin_modo.iter().copied().filter(|d| !self.f.contains_key(d) && !self.f.contains_key(&(d | 1))).collect();
        let cx = self.contexto();
        let vale = |d: u64| parece_inicio(cx.bin, d) && {
            let a = analizar(&cx, d, u64::MAX, false, &[], 400);
            !a.invalido && !a.descuadre && a.instrucciones > 0
        };
        let votos: Vec<(u64, bool, bool)> = dudosos.into_par_iter().map(|d| (d, vale(d), vale(d | 1))).collect();
        let cuenta = |t: bool| votos.iter().filter(|v| v.1 != v.2 && v.2 == t).count() + self.f.keys().filter(|d| (*d & 1 == 1) == t).count();
        let thumb = cuenta(true) > cuenta(false);
        for (d, a, t) in votos {
            if a || t {
                self.agregar(d | u64::from(if a == t { thumb } else { t }), None, Origen::EhFrame);
            }
        }
    }

    /// Entradas de la PLT o de `__stubs`, con la ranura a la que saltan.
    fn trampolines(&self) -> Vec<(u64, u64)> {
        let cx = self.contexto();
        let mut v = vec![];
        for &(ini, fin) in &self.c.trampolines {
            let fin = fin.min(ini.saturating_add(1 << 26));
            let paso = if self.c.bin.arquitectura == Arquitectura::X86 { 2 } else { 4 };
            let mut p = ini;
            while p < fin {
                let a = if self.c.bin.es_codigo(p) { analizar(&cx, p, fin, false, &[], 6) } else { return v };
                match a.trampolin {
                    Some(r) => {
                        // El relleno que precede a la entrada no forma parte de ella. No se salta antes de reconocerla:
                        // a mitad de una instrucción, cualquier desplazamiento con ceros parecería relleno.
                        let q = saltar_relleno(&self.c.bin, p);
                        let propio = q > p && q < fin && analizar(&cx, q, fin, false, &[], 6).trampolin == Some(r);
                        v.push((if propio { q } else { p }, r));
                        p = a.fin_contiguo(p).max(p + 1).next_multiple_of(paso);
                    }
                    None => p += paso,
                }
            }
        }
        v
    }

    fn ordenar(&mut self) {
        if self.orden.len() != self.f.len() || self.orden.is_empty() {
            self.orden = self.f.keys().copied().collect();
            self.orden.par_sort_unstable();
        }
    }

    /// Inicio de la función con rango declarado que contiene `dir` en su interior.
    fn dentro(&self, dir: u64) -> Option<u64> {
        let i = self.orden.partition_point(|d| *d <= dir);
        // Con rangos anidados (ensamblador a mano) puede no ser la inmediata anterior.
        self.orden[..i].iter().rev().take(4).copied().find(|d| *d != dir && self.f[d].fin.is_some_and(|f| dir < f))
    }

    /// Analiza lo pendiente y sigue los CALL hasta que no aparezcan funciones nuevas.
    fn llamadas(&mut self) {
        for _ in 0..VUELTAS {
            self.ordenar();
            let trabajo: Vec<(u64, u64, bool)> = self
                .orden
                .par_iter()
                .enumerate()
                .filter_map(|(i, d)| {
                    let f = &self.f[d];
                    let sig = self.orden.get(i + 1).copied().unwrap_or(u64::MAX);
                    // El rango nunca invade la función siguiente: el trabajo por vuelta es lineal en el código.
                    let tope = f.fin.unwrap_or(u64::MAX).min(sig);
                    let caduco = match &f.analisis {
                        None => true,
                        Some(a) => f.tope > tope && a.fin().is_some_and(|z| z > tope),
                    };
                    caduco.then_some((*d, tope, f.fin.is_some()))
                })
                .collect();
            if trabajo.is_empty() {
                if self.sin_retorno() {
                    continue;
                }
                return;
            }
            let cx = self.contexto();
            let hechos: Vec<(u64, u64, Analisis)> = trabajo
                .into_par_iter()
                .map(|(d, tope, cerrado)| {
                    let i = self.aterrizajes.partition_point(|x| *x <= d);
                    let j = self.aterrizajes.partition_point(|x| *x < tope).max(i);
                    (d, tope, analizar(&cx, d, tope, cerrado, &self.aterrizajes[i..j], u32::MAX))
                })
                .collect();
            let mut nuevas: Vec<(u64, Origen)> = vec![];
            for (d, tope, a) in hechos {
                let Some(f) = self.f.get_mut(&d) else { continue };
                let o = if f.origen.es_seguro() { Origen::Llamada } else { Origen::LlamadaDudosa };
                nuevas.extend(a.llamadas.iter().map(|x| (*x, o)));
                nuevas.extend(a.dudosas.iter().map(|x| (*x, Origen::LlamadaDudosa)));
                (f.analisis, f.tope) = (Some(a), tope);
                self.vuelven.remove(&d);
            }
            nuevas.par_sort_unstable();
            nuevas.dedup_by_key(|n| n.0);
            let nuevas: Vec<_> = nuevas
                .into_par_iter()
                .filter(|(d, o)| self.f.contains_key(d) || (self.admisible(*d) && self.dentro(*d).is_none() && (*o == Origen::Llamada || self.verosimil(*d))))
                .collect();
            for (d, o) in nuevas {
                self.agregar(d, None, o);
            }
        }
        self.ordenar();
    }

    /// Marca las funciones que no vuelven y manda repetir el análisis de quienes las llaman si eso acorta su final.
    fn sin_retorno(&mut self) -> bool {
        // Una función vuelve si llega a un retorno cruzando solo llamadas a funciones que vuelven. Primero se comprueba con el
        // camino que guardó cada análisis; lo que quede sin demostrar es poco y se recorre otra vez suponiendo que no vuelve.
        let mut dudosas: FxHashSet<u64> = self
            .orden
            .par_iter()
            .copied()
            .filter(|d| {
                let f = &self.f[d];
                !self.vuelven.contains(d) && !self.no_retornan.contains(d) && !f.fragmento && f.analisis.as_ref().is_some_and(|a| !a.desborda && !a.invalido && a.instrucciones > 0)
            })
            .collect();
        loop {
            let vuelven: Vec<u64> = dudosas
                .par_iter()
                .copied()
                .filter(|d| {
                    let v = self.f[d].analisis.as_ref().and_then(|a| a.vuelta.as_ref());
                    v.is_some_and(|v| v.iter().all(|x| !dudosas.contains(x) && !self.no_retornan.contains(x)))
                })
                .collect();
            if vuelven.is_empty() {
                break;
            }
            for d in vuelven {
                dudosas.remove(&d);
                self.vuelven.insert(d);
            }
        }
        let mut supuestas = if dudosas.is_empty() { FxHashSet::default() } else { self.no_retornan.clone() };
        supuestas.extend(&dudosas);
        for vuelta in 0.. {
            let cx = Contexto { bin: &self.c.bin, got: self.c.got, ranuras: &self.ranuras, no_retornan: &supuestas, datos_citados: &self.datos_citados };
            let vuelven: Vec<u64> = dudosas
                .par_iter()
                .copied()
                .filter(|d| {
                    let f = &self.f[d];
                    let i = self.aterrizajes.partition_point(|x| x <= d);
                    let j = self.aterrizajes.partition_point(|x| *x < f.tope).max(i);
                    let a = analizar(&cx, *d, f.tope, f.fin.is_some(), &self.aterrizajes[i..j], u32::MAX);
                    a.retorna || a.indirecto || a.invalido || a.desborda || a.saltos.iter().any(|s| !supuestas.contains(&s.0))
                })
                .collect();
            if vuelven.is_empty() {
                break;
            }
            if vuelta == VUELTAS {
                return false;
            }
            for d in vuelven {
                dudosas.remove(&d);
                supuestas.remove(&d);
                self.vuelven.insert(d);
            }
        }
        if dudosas.is_empty() {
            return false;
        }
        self.no_retornan.extend(&dudosas);
        let nuevas = dudosas;
        let mut alguna = false;
        for f in self.f.values_mut() {
            if f.analisis.as_ref().is_some_and(|a| a.llamadas.iter().any(|l| nuevas.contains(l))) {
                f.analisis = None;
                alguna = true;
            }
        }
        alguna
    }

    /// Comprueba que en `dir` hay código coherente y que la dirección parece el principio de algo.
    fn verosimil(&self, dir: u64) -> bool {
        parece_inicio(&self.c.bin, dir) && {
            let a = analizar(&self.contexto(), dir, u64::MAX, false, &[], 2000);
            !a.invalido && !a.descuadre && a.instrucciones > 0
        }
    }

    fn cobertura(&self) -> Vec<(u64, u64)> {
        let mut v: Vec<(u64, u64)> = vec![];
        for (d, f) in &self.f {
            if let Some(z) = f.fin {
                v.push((self.bytes(*d), z));
            }
            if let Some(a) = &f.analisis {
                v.extend_from_slice(&a.bloques);
                v.extend_from_slice(&a.tablas);
            }
        }
        v.extend_from_slice(&self.c.trampolines);
        v.extend_from_slice(&self.c.no_codigo);
        v.par_sort_unstable();
        fundir(&mut v);
        v
    }

    fn probar(&mut self, mut v: Vec<(u64, Origen)>) {
        self.ordenar();
        v.par_sort_unstable();
        v.dedup_by_key(|x| x.0);
        let cubierto = self.cobertura();
        let buenas: Vec<_> = v
            .into_par_iter()
            .filter(|(d, _)| self.f.contains_key(d) || (tramo(&cubierto, *d).is_none() && self.admisible(*d) && self.verosimil(*d)))
            .collect();
        for (d, o) in buenas {
            self.agregar(d, None, o);
        }
    }

    /// Direcciones de función en datos y en instrucciones.
    fn citas(&mut self, datos: bool) {
        let bin = &self.c.bin;
        let mut v: Vec<(u64, Origen)> = vec![];
        let mut tablas = vec![];
        for (d, f) in &self.f {
            let Some(a) = &f.analisis else { continue };
            tablas.extend_from_slice(&a.tablas);
            // `_start` recibe del compilador la dirección de `main`, y a veces las de inicio y cierre.
            let o = if Some(*d) == bin.entrada && bin.formato == Formato::Elf { Origen::ArgumentoDeEntrada } else { Origen::PunteroEnCodigo };
            v.extend(a.citas.iter().filter(|x| bin.es_codigo(**x)).map(|x| (*x, o)));
        }
        if !datos {
            return self.probar(v);
        }
        v.extend(self.c.punteros.iter().filter(|p| bin.es_codigo(**p)).map(|p| (*p, Origen::PunteroEnDatos)));
        if !self.c.punteros_precisos {
            let n = bin.arquitectura.bytes_puntero();
            let (min, max) = bin.regiones.iter().filter(|r| r.x).fold((u64::MAX, 0), |(a, z), r| (a.min(r.dir), z.max(r.fin())));
            tablas.extend(self.tablas_absolutas());
            fundir(&mut tablas);
            let tablas = &tablas;
            let orden = bin.orden();
            let hallados: Vec<u64> = bin
                .regiones
                .par_iter()
                .filter(|r| !r.x && r.nombre != ".eh_frame")
                .flat_map_iter(|r| {
                    let salto = (r.dir.wrapping_neg() % n as u64) as usize;
                    r.datos.get(salto..).unwrap_or(&[]).chunks_exact(n).enumerate().filter_map(move |(i, t)| {
                        let v = if n == 8 { orden.u64(t, 0) } else { orden.u32(t, 0).map(u64::from) }?;
                        (v >= min && v < max && tramo(tablas, r.dir + (salto + i * n) as u64).is_none()).then_some(v)
                    })
                })
                .filter(|v| bin.es_codigo(*v))
                .collect();
            v.extend(hallados.into_iter().map(|d| (d, Origen::PunteroEnDatos)));
        }
        self.probar(v);
    }

    /// Tablas de `jmp [tabla + índice*n]` en código sin independencia de posición. Se buscan por sus bytes porque la función
    /// que las usa puede no haberse encontrado todavía, y sus casos se tomarían por funciones.
    fn tablas_absolutas(&self) -> Vec<(u64, u64)> {
        let bin = &self.c.bin;
        let n = bin.arquitectura.bytes_puntero() as u64;
        if !bin.arquitectura.es_x86() {
            return vec![];
        }
        let escala = if n == 8 { 0xc5 } else { 0x85 };
        let mut v: Vec<(u64, u64)> = bin
            .regiones
            .par_iter()
            .filter(|r| r.x)
            .flat_map_iter(|r| {
                r.datos.windows(7).enumerate().filter(move |(_, w)| w[0] == 0xff && w[1] == 0x24 && w[2] & 0xc7 == escala).map(|(i, w)| (u64::from(u32::from_le_bytes([w[3], w[4], w[5], w[6]])), r.dir + i as u64))
            })
            .filter(|(t, _)| bin.region(*t).is_some_and(|r| !r.x))
            .collect();
        v.par_sort_unstable();
        v.dedup_by_key(|t| t.0);
        let inicios: Vec<u64> = v.iter().map(|t| t.0).collect();
        for (i, t) in v.iter_mut().enumerate() {
            let (dir, sitio) = *t;
            let sig = inicios.get(i + 1).copied().unwrap_or(u64::MAX);
            let mut p = dir;
            while p < sig && bin.puntero(p).is_some_and(|x| bin.es_codigo(x) && x.abs_diff(sitio) < 1 << 16) {
                p += n;
            }
            t.1 = p;
        }
        v.retain(|t| t.1 > t.0);
        v
    }

    /// Destinos de saltos que abandonan su función: otras funciones, o trozos suyos si el marco sigue montado.
    fn colas(&mut self) {
        let mut v = vec![];
        let mut trozos = vec![];
        for (d, f) in &self.f {
            for (t, con_marco) in f.analisis.iter().flat_map(|a| &a.saltos) {
                if *con_marco { trozos.push((*t, *d)) } else { v.push((*t, Origen::SaltoDeCola)) }
            }
        }
        self.probar(v);
        self.ordenar();
        trozos.sort_unstable();
        trozos.dedup_by_key(|t| t.0);
        let cubierto = self.cobertura();
        for (t, d) in trozos {
            if tramo(&cubierto, t).is_none() && self.agregar(t, None, Origen::SaltoDeCola)
                && let Some(f) = self.f.get_mut(&t)
            {
                f.fragmento = true;
                f.padre = Some(d);
            }
        }
    }

    /// Sigue las llamadas y descarta los falsos inicios hasta que nada cambie.
    fn asentar(&mut self) {
        for _ in 0..VUELTAS {
            self.llamadas();
            if !self.depurar() {
                return;
            }
        }
        self.llamadas();
    }

    /// Ninguna función salta a mitad de otra. Si ocurre, uno de los dos inicios sobra: el que solo era probable y nadie llama
    /// o, si ambos lo son, el segundo.
    fn depurar(&mut self) -> bool {
        self.ordenar();
        let debil = |d: &u64| self.f.get(d).is_some_and(|f| f.origen > Origen::LlamadaDudosa && !f.fragmento && f.fin.is_none());
        let mut pares: Vec<(u64, u64)> = self
            .orden
            .par_iter()
            .flat_map_iter(|d| {
                let a = self.f[d].analisis.as_ref();
                a.into_iter().flat_map(|a| &a.saltos).filter_map(|s| {
                    let i = self.orden.partition_point(|x| *x <= s.0);
                    let g = *self.orden.get(i.checked_sub(1)?)?;
                    // Con el marco montado tampoco se salta al inicio de otra.
                    let dentro = (g != s.0 || (s.1 && g > *d && debil(&g))) && g != *d && self.f[&g].analisis.as_ref().is_some_and(|a| tramo(&a.bloques, s.0).is_some());
                    let sobra = match (debil(d), debil(&g)) {
                        (true, true) => (*d).max(g),
                        (true, false) => *d,
                        (false, true) if g > *d => g,
                        _ => return None,
                    };
                    dentro.then_some((sobra, if sobra == *d { g } else { *d }))
                })
            })
            .collect();
        // Una función que sigue corriendo hasta dentro de la siguiente demuestra que esa no empieza ahí.
        pares.par_extend(self.orden.par_windows(2).filter_map(|w| {
            let (d, g) = (&self.f[&w[0]], &self.f[&w[1]]);
            let sigue = d.fin.is_none() && d.tope == w[1] && d.analisis.as_ref().is_some_and(|a| a.desborda);
            (sigue && debil(&w[1]) && g.origen >= d.origen).then_some((w[1], w[0]))
        }));
        if pares.is_empty() {
            return false;
        }
        for (sobra, _) in &pares {
            self.f.remove(sobra);
            self.vetados.insert(*sobra);
        }
        for (_, queda) in pares {
            // Su límite era el inicio falso: hay que volver a recorrerla.
            if let Some(f) = self.f.get_mut(&queda)
                && f.fin.is_none()
            {
                f.analisis = None;
            }
        }
        self.orden.clear();
        true
    }

    /// Lo que llama directamente una función segura también lo es, aunque se encontrara antes por otra vía.
    fn propagar(&mut self) {
        self.ordenar();
        let mut pila: Vec<u64> = self.orden.iter().copied().filter(|d| self.f[d].origen.es_seguro()).collect();
        while let Some(d) = pila.pop() {
            let destinos = self.f[&d].analisis.as_ref().map(|a| a.llamadas.clone()).unwrap_or_default();
            for t in destinos {
                if let Some(f) = self.f.get_mut(&t)
                    && !f.origen.es_seguro()
                {
                    f.origen = Origen::Llamada;
                    f.fragmento = false;
                    pila.push(t);
                }
            }
        }
    }

    /// Busca código en lo que nadie ha recorrido. Devuelve si encontró algo.
    fn huecos(&mut self) -> bool {
        self.ordenar();
        let cubierto = self.cobertura();
        let mut huecos = vec![];
        for r in self.c.bin.regiones.iter().filter(|r| r.x) {
            let (mut p, fin) = (r.dir, r.dir + r.datos.len() as u64);
            let i = cubierto.partition_point(|t| t.1 <= p);
            for t in &cubierto[i..] {
                if t.0 >= fin {
                    break;
                }
                if t.0 > p {
                    huecos.push((p, t.0));
                }
                p = p.max(t.1);
            }
            if p < fin {
                huecos.push((p, fin));
            }
        }
        // El otro modo de ARM solo se prueba si el programa lo usa de verdad: casi cualquier código A32 parece también Thumb.
        let avaladas = |t: u64| self.f.iter().filter(|(d, f)| f.origen <= Origen::Llamada && *d & 1 == t).count();
        let mezcla = self.arm() && { let (a, t) = (avaladas(0), avaladas(1)); a.min(t) * 100 > a + t };
        let cx = self.contexto();
        let fija = self.c.bin.arquitectura.alineacion();
        let nuevas: Vec<u64> = huecos
            .par_iter()
            .flat_map_iter(|&(ini, fin)| {
                let (mut v, mut p) = (vec![], ini);
                let mut propios: Vec<(u64, u64)> = vec![];
                let mut ultimo = ini;
                // En datos incrustados cada intento fallido se gasta entero: tras varios seguidos se mira menos.
                let mut tope = 20_000u32;
                loop {
                    let q = saltar_relleno(&self.c.bin, p);
                    if q >= fin {
                        break;
                    }
                    // Trozo de una función recién hallada en este mismo hueco.
                    if let Some(t) = propios.iter().find(|t| q >= t.0 && q < t.1) {
                        p = t.1;
                        continue;
                    }
                    // Tras una función hallada solo hay otra función: lo anterior no continúa.
                    let mut q = q;
                    let a = if self.arm() {
                        // Primero en el modo de lo que hay delante.
                        let i = self.orden.partition_point(|d| *d <= q);
                        let modo = v.last().or(i.checked_sub(1).map(|i| &self.orden[i])).map_or(0, |d| d & 1);
                        let mut a = Analisis::default();
                        for d in [q | modo, q | (modo ^ 1)].into_iter().take(1 + usize::from(mezcla)) {
                            if parece_inicio(&self.c.bin, d) {
                                a = analizar(&cx, d, fin, false, &[], tope);
                                if !a.invalido && !a.descuadre && a.instrucciones > 0 {
                                    q = d;
                                    break;
                                }
                            }
                        }
                        a
                    } else if q > p || p == ultimo || parece_inicio(&self.c.bin, q) { analizar(&cx, q, fin, false, &[], tope) } else { Analisis::default() };
                    // Un salto al interior de otra función delata un bloque suyo que no se supo alcanzar.
                    let ajeno = a.saltos.iter().any(|s| !self.f.contains_key(&s.0) && (tramo(&cubierto, s.0).is_some() || (s.0 >= ini && s.0 < q && v.binary_search(&s.0).is_err())));
                    // La PLT perezosa de PowerPC es una fila de saltos sueltos, uno por función importada.
                    let perezosa = self.c.bin.arquitectura.es_ppc() && self.c.bin.u32(q).is_some_and(|w| w >> 26 == 18 && w & 1 == 0);
                    let termina = a.retorna || a.indirecto || !a.saltos.is_empty() || !a.llamadas.is_empty();
                    let z = a.fin_contiguo(q);
                    if !a.invalido && !a.descuadre && !ajeno && termina && a.instrucciones > 0 && !perezosa && self.admisible(q) {
                        v.push(q);
                        tope = 20_000;
                        propios.extend_from_slice(&a.bloques);
                        if self.arm() || self.c.bin.arquitectura == Arquitectura::M68k {
                            propios.extend_from_slice(&a.tablas);
                        }
                        propios.retain(|t| t.1 > z);
                        p = if self.arm() { z.max(self.bytes(q) + 2) } else { z.max(q + 1) };
                        ultimo = p;
                        continue;
                    }
                    tope = (tope / 2).max(300);
                    if fija > 1 {
                        p = self.bytes(z.max(q + fija));
                    } else {
                        p = z.max(q + 1).next_multiple_of(16);
                    }
                }
                v
            })
            .collect();
        let mut alguna = false;
        for d in nuevas {
            alguna |= self.agregar(d, None, Origen::Hueco);
        }
        alguna
    }

    /// Separa de las funciones los trozos fríos que tienen su propia entrada en los datos de excepciones.
    fn fragmentos(&mut self) {
        self.ordenar();
        let mut llamadas: FxHashSet<u64> = self.c.punteros.iter().copied().collect();
        let mut saltos: FxHashMap<u64, (u64, bool)> = FxHashMap::default();
        for d in &self.orden {
            let Some(a) = &self.f[d].analisis else { continue };
            llamadas.extend(a.llamadas.iter().chain(&a.citas));
            for (t, con_marco) in &a.saltos {
                let s = saltos.entry(*t).or_insert((*d, false));
                s.1 |= con_marco;
            }
        }
        let marcas: Vec<(u64, Option<u64>)> = self
            .orden
            .par_iter()
            .filter_map(|d| {
                let f = &self.f[d];
                if f.fragmento {
                    return f.padre.is_none().then(|| saltos.get(d).map(|p| (*d, Some(p.0)))).flatten();
                }
                if !matches!(f.origen, Origen::EhFrame | Origen::Pdata) || llamadas.contains(d) {
                    return None;
                }
                let origen = saltos.get(d).map(|s| s.0);
                // Solo se llega con un salto y acaba en una función que no vuelve: el compilador no salta así a otra función.
                if origen.is_some() && self.no_retornan.contains(d) {
                    return Some((*d, origen));
                }
                if saltos.get(d).is_some_and(|s| s.1) {
                    return Some((*d, origen));
                }
                // Parte fría a la que solo se entra por una excepción.
                let i = self.aterrizajes.partition_point(|x| x < d);
                if f.sospechoso && self.aterrizajes.get(i).is_some_and(|x| f.fin.is_some_and(|z| *x < z)) {
                    return Some((*d, origen));
                }
                // ¿Vuelve al interior de la función que salta aquí?
                let vuelve = f.analisis.as_ref().and_then(|a| a.saltos.iter().find_map(|s| self.dentro(s.0).filter(|_| !self.f.contains_key(&s.0))));
                match (f.sospechoso, origen, vuelve) {
                    (true, None, None) => None,
                    (true, o, v) => Some((*d, o.or(v))),
                    (false, Some(o), Some(v)) if o == v => Some((*d, Some(o))),
                    _ => None,
                }
            })
            .collect();
        for (d, padre) in marcas {
            if let Some(f) = self.f.get_mut(&d) {
                f.fragmento = true;
                f.padre = padre;
            }
        }
    }

    fn terminar(&mut self) -> (Vec<Candidata>, Vec<Fragmento>, Vec<(u64, u64)>) {
        let (mut funciones, mut fragmentos, mut thunks) = (vec![], vec![], vec![]);
        for (i, d) in self.orden.iter().enumerate() {
            let f = &self.f[d];
            let sig = self.orden.get(i + 1).copied().unwrap_or(u64::MAX);
            let fin = f.fin.or_else(|| f.analisis.as_ref().and_then(Analisis::fin).map(|z| z.min(self.bytes(sig))).filter(|z| z > d));
            if f.fragmento {
                // Un trozo puede saltar desde otro trozo: se sube hasta la función.
                let mut padre = f.padre;
                for _ in 0..16 {
                    match padre.and_then(|p| self.f.get(&p)) {
                        Some(p) if p.fragmento => padre = p.padre,
                        _ => break,
                    }
                }
                fragmentos.push(Fragmento { dir: *d, fin, padre: padre.filter(|p| p != d) });
                continue;
            }
            if let Some(r) = f.analisis.as_ref().and_then(|a| a.trampolin) {
                thunks.push((*d, r));
            }
            funciones.push(Candidata {
                dir: *d,
                fin,
                nombre: None,
                origen: f.origen,
                confianza: if f.origen.es_seguro() { Confianza::Segura } else { Confianza::Probable },
                no_retorna: self.no_retornan.contains(d),
            });
        }
        (funciones, fragmentos, thunks)
    }
}
