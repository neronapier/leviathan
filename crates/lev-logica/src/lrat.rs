//! Comprobador independiente de pruebas. No comparte código con el solucionador: solo lee el registro
//! de cláusulas y repasa cada paso por propagación unitaria guiada (formato LRAT, sin RAT).
use crate::aig::{Aig, Lit};
use rustc_hash::FxHashMap;

/// Registro plano: cada paso ocupa `[tipo, id, n, literales.., m, pistas..]`.
#[derive(Default, Clone)]
pub struct Prueba {
    pub datos: Vec<u32>,
    pub pasos: usize,
}
const ORIGINAL: u32 = 0;
const DERIVADA: u32 = 1;
const BORRADA: u32 = 2;
impl Prueba {
    /// Cláusula que define la puerta `var`.
    pub fn original(&mut self, id: u32, lits: &[u32], var: u32) {
        self.anotar(ORIGINAL, id, lits, &[var]);
    }
    pub fn derivada(&mut self, id: u32, lits: &[u32], pistas: &[u32]) {
        self.anotar(DERIVADA, id, lits, pistas);
    }
    pub fn borrada(&mut self, id: u32) {
        self.anotar(BORRADA, id, &[], &[]);
    }
    fn anotar(&mut self, tipo: u32, id: u32, lits: &[u32], pistas: &[u32]) {
        self.datos.extend([tipo, id, lits.len() as u32]);
        self.datos.extend(lits);
        self.datos.push(pistas.len() as u32);
        self.datos.extend(pistas);
        self.pasos += 1;
    }
}

/// Comprueba que toda cláusula original se sigue de las puertas de `g`, que toda derivada es correcta
/// y que alguna de ellas afirma `objetivo` (es la vacía o la formada solo por ese literal).
pub fn comprobar(g: &Aig, p: &Prueba, objetivo: Lit) -> Result<(), String> {
    let mut vivas: FxHashMap<u32, (usize, usize)> = FxHashMap::default();
    let mut valor: Vec<u8> = vec![0; g.tam()]; // 0 libre, 1 cierto, 2 falso
    let (mut i, mut probado) = (0, false);
    let d = &p.datos;
    let tomar = |i: &mut usize| -> Result<u32, String> {
        let v = *d.get(*i).ok_or("prueba truncada")?;
        *i += 1;
        Ok(v)
    };
    while i < d.len() {
        let (tipo, id, n) = (tomar(&mut i)?, tomar(&mut i)?, tomar(&mut i)? as usize);
        let lits = i..i + n;
        i += n;
        let m = tomar(&mut i)? as usize;
        let pistas = i..i + m;
        i += m;
        let (Some(cl), Some(ps)) = (d.get(lits.clone()), d.get(pistas)) else { return Err("prueba truncada".into()) };
        if cl.iter().any(|l| (*l >> 1) as usize >= g.tam() || *l < 2) {
            return Err(format!("literal desconocido en {id}"));
        }
        match tipo {
            ORIGINAL => {
                if ps.len() != 1 || !define(g, ps[0] as usize, cl) {
                    return Err(format!("la cláusula {id} no se sigue del circuito"));
                }
            }
            DERIVADA => {
                let mut puestos = vec![];
                let mut asigna = |v: &mut Vec<u8>, l: u32| {
                    v[(l >> 1) as usize] = 1 + (l & 1) as u8;
                    puestos.push(l >> 1);
                };
                let falso = |v: &Vec<u8>, l: u32| v[(l >> 1) as usize] == 2 - (l & 1) as u8;
                let mut ok = false;
                for &l in cl {
                    if falso(&valor, l ^ 1) {
                        ok = true; // contiene un literal y su contrario
                    }
                    asigna(&mut valor, l ^ 1);
                }
                for h in ps {
                    if ok {
                        break;
                    }
                    let Some(&(a, b)) = vivas.get(h) else { return Err(format!("pista {h} inexistente en {id}")) };
                    let mut resto = d[a..b].iter().filter(|l| !falso(&valor, **l));
                    match (resto.next(), resto.next()) {
                        (None, _) => ok = true,
                        (Some(&l), None) => asigna(&mut valor, l),
                        _ => return Err(format!("la pista {h} no es unitaria en {id}")),
                    }
                }
                for v in puestos {
                    valor[v as usize] = 0;
                }
                if !ok {
                    return Err(format!("la cláusula {id} no queda probada"));
                }
                probado |= cl.iter().all(|l| *l == objetivo.0);
            }
            BORRADA => {
                vivas.remove(&id).ok_or("se borra una cláusula inexistente")?;
                continue;
            }
            _ => return Err("paso desconocido".into()),
        }
        if vivas.insert(id, (lits.start, lits.end)).is_some() {
            return Err(format!("identificador {id} repetido"));
        }
    }
    if probado { Ok(()) } else { Err("la prueba no llega al objetivo".into()) }
}

/// ¿Es cierta la cláusula en toda asignación compatible con la puerta `v` y las de sus hijos?
fn define(g: &Aig, v: usize, cl: &[u32]) -> bool {
    if v >= g.tam() {
        return false;
    }
    // Hojas: hijos que son entradas y nietos. Como mucho cuatro.
    let Some((a, b)) = g.puerta(v) else { return false };
    let mut hojas: Vec<usize> = vec![];
    let mut hoja = |x: usize| {
        if x != 0 && !hojas.contains(&x) {
            hojas.push(x);
        }
    };
    for h in [a, b] {
        match g.puerta(h.var()) {
            Some((x, y)) => {
                hoja(x.var());
                hoja(y.var());
            }
            None => hoja(h.var()),
        }
    }
    (0..1u32 << hojas.len()).all(|k| {
        let mut val: Vec<(usize, bool)> = hojas.iter().enumerate().map(|(i, h)| (*h, k >> i & 1 == 1)).collect();
        val.push((0, false));
        let lee = |val: &[(usize, bool)], l: Lit| val.iter().find(|x| x.0 == l.var()).map(|x| x.1 ^ l.neg());
        for n in [a.var(), b.var(), v] {
            let Some((x, y)) = g.puerta(n) else { continue };
            let (Some(x), Some(y)) = (lee(&val, x), lee(&val, y)) else { return false };
            match lee(&val, Lit(n as u32 * 2)) {
                // Un hijo puede ser también nieto: solo valen las asignaciones coherentes.
                Some(z) if z != (x & y) => return true,
                Some(_) => {}
                None => val.push((n, x & y)),
            }
        }
        cl.iter().any(|l| lee(&val, Lit(*l)) == Some(true))
    })
}
