//! Reglas que dependen de constantes calculadas por el compilador (divisiones hechas con productos). De la
//! forma y sus constantes sale un divisor candidato, y la igualdad se demuestra para esas constantes antes
//! de usarla. Lo que no se demuestra no se aplica.
use crate::lengua::*;
use crate::reglas::*;
use egg::{Id, Pattern, Rewrite, Subst, Symbol, Var};
use lev_logica::Veredicto;
use lev_nucleo::ir::{Grafo, masc, signo};
use rustc_hash::FxHashMap;
use std::sync::{Mutex, OnceLock};

/// Cómo se calcula el divisor `kd`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Calculo {
    /// No hay constante nueva; solo se demuestra para las constantes presentes.
    Nada,
    /// Parte entera de x·(m + suma·2^W)/2^(base + j + suma), sin signo; k es un desplazamiento previo de x.
    SinSigno { suma: bool, base: Base },
    /// Lo mismo con signo: x·(m + suma·2^W)/2^(W + j), con suma en -1, 0, 1.
    ConSigno { suma: i8, neg: bool },
    /// 2^j
    Potencia,
    /// Inverso de m: x·m < k, quizá con suma y rotación, comprueba que kd divida a x.
    Inverso,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Base {
    W,
    Cero,
}
use Anchos::*;
use Calculo::*;

pub type FilaMagica = (String, Anchos, String, String, Vec<&'static str>, Calculo);
/// Formas reconocidas. Las variantes con signo se generan combinando el producto, el desplazamiento y la corrección.
pub fn filas() -> Vec<FilaMagica> {
    let mut v: Vec<FilaMagica> = vec![];
    let mut mas = |n: &str, a, i: &str, d: &str, c: &[&'static str], k| v.push((n.into(), a, i.into(), d.into(), c.to_vec(), k));
    let cabe_s = "(eq.W (sext.C (trunc.C m)) m)";
    let cabe_u = "(eq.W (and m mascara) m)";
    let doble = "(not (ult.W w 2c))";
    // Productos de doble ancho: se llevan a la mitad alta del ancho corto.
    mas("alta-s", ParesEnteros, "(trunc.C (sar (mul (sext.C x:C) m) j))", "(sar (mulhs x:C (trunc.C m)) (trunc.C (sub j c)))", &[cabe_s, doble, "(ult.W j w)", "(not (ult.W j c))"], Nada);
    mas("alta-s-shr", ParesEnteros, "(trunc.C (shr (mul (sext.C x:C) m) c))", "(mulhs x:C (trunc.C m))", &[cabe_s, doble], Nada);
    mas("alta-s-signo", ParesEnteros, "(slt.W (mul (sext.C x:C) m) 0)", "(slt.C (mulhs x:C (trunc.C m)) 0)", &[cabe_s, doble], Nada);
    mas("alta-u", ParesEnteros, "(shr (mul (zext.C x:C) m) j)", "(zext.C (shr (mulhu x:C (trunc.C m)) (trunc.C (sub j c))))", &[cabe_u, doble, "(ult.W j w)", "(not (ult.W j c))"], Nada);
    // Desplazamientos encadenados: con las dos cantidades libres no se consigue demostrar a 32 y 64 bits.
    for o in ["shr", "sar"] {
        mas(&format!("{o}-{o}"), Enteros, &format!("({o} ({o} x k) j)"), &format!("({o} x (add k j))"), &["(ult.W k w)", "(ult.W j w)"], Nada);
    }
    // Sin signo.
    let sin = |suma, base| SinSigno { suma, base };
    mas("div-u", Enteros, "(shr (mulhu x m) j)", "(divu x kd)", &["(ult.W j w)"], sin(false, Base::W));
    mas("div-u-0", Enteros, "(mulhu x m)", "(divu x kd)", &[], sin(false, Base::W));
    mas("div-u-previo", Enteros, "(shr (mulhu (shr x k) m) j)", "(divu x kd)", &["(ult.W j w)", "(ult.W k w)"], sin(false, Base::W));
    mas("div-u-previo-0", Enteros, "(mulhu (shr x k) m)", "(divu x kd)", &["(ult.W k w)"], sin(false, Base::W));
    let suma = "(add (shr (sub x (mulhu x m)) 1) (mulhu x m))";
    mas("div-u-suma", Enteros, &format!("(shr {suma} j)"), "(divu x kd)", &["(ult.W j w)"], sin(true, Base::W));
    mas("div-u-suma-0", Enteros, suma, "(divu x kd)", &[], sin(true, Base::W));
    mas("div-u-corta", ParesEnteros, "(shr (mul (zext.C x:C) m) j)", "(zext.C (divu x:C kd))", &["(ult.W j w)"], sin(false, Base::Cero));
    mas("div-u-alta-corta", ParesEnteros, "(mulhu (zext.C x:C) m)", "(zext.C (divu x:C kd))", &[], sin(false, Base::W));
    // Multiplicadores que solo valen porque el dividendo ya es un cociente, y por tanto pequeño.
    mas("div-u-acotada", Enteros, "(shr (mulhu (divu x ks) m) j)", "(divu (divu x ks) kd)", &["(ult.W j w)"], sin(false, Base::W));
    mas("div-u-acotada-0", Enteros, "(mulhu (divu x ks) m)", "(divu (divu x ks) kd)", &[], sin(false, Base::W));
    mas("div-u-corta-acotada", ParesEnteros, "(shr (mul (zext.C (divu x:C ks:C)) m) j)", "(zext.C (divu (divu x:C ks:C) kd:C))", &["(ult.W j w)"], sin(false, Base::Cero));
    // Con signo: producto, desplazamiento y corrección del redondeo. El signo va como comparación, que es la
    // forma a la que las reglas fijas llevan todas las demás.
    for (s, h) in [(0i8, "(mulhs x m)"), (1, "(add (mulhs x m) x)"), (-1, "(sub (mulhs x m) x)")] {
        for (t, j) in [(h.to_string(), ""), (format!("(sar {h} j)"), "-j")] {
            let c: &[&'static str] = if j.is_empty() { &[] } else { &["(ult.W j w)"] };
            mas(&format!("div-s{s}{j}-resta"), Enteros, &format!("(sub {t} (sext.1 (slt.W x 0)))"), "(divs x kd)", c, ConSigno { suma: s, neg: false });
            mas(&format!("div-s{s}{j}-bit"), Enteros, &format!("(add {t} (zext.1 (slt.W {h} 0)))"), "(divs x kd)", c, ConSigno { suma: s, neg: false });
            mas(&format!("div-s{s}{j}-neg"), Enteros, &format!("(sub (sext.1 (slt.W x 0)) {t})"), "(divs x kd)", c, ConSigno { suma: s, neg: true });
        }
    }
    // Potencias de dos con signo.
    mas("div-2j-si", Enteros, "(sar (si (slt.W x 0) (add x k) x) j)", "(divs x kd)", &["(eq.W k (sub (shl 1 j) 1))", "(ult.W j w-1)"], Potencia);
    mas("div-2j-mascara", Enteros, "(sar (add x (shr (sar x w-1) k)) j)", "(divs x kd)", &["(eq.W (add k j) w)", "(ult.W j w-1)"], Potencia);
    mas("div-2", Enteros, "(sar (add x (shr x w-1)) 1)", "(divs x 2)", &[], Nada);
    mas("resto-2j", Enteros, "(sub (and (add x (shr (sar x w-1) j)) k) (shr (sar x w-1) j))", "(restos x (add k 1))", &["(eq.W k (shr -1 j))", "(slt.W 0 k)", "(slt.W 0 (add k 1))"], Nada);
    mas("resto-2j-resta", Enteros, "(sub x (and (si (slt.W x 0) (add x k) x) m))", "(restos x (add k 1))", &["(eq.W m (not k))", "(eq.W (and k (add k 1)) 0)", "(slt.W 0 k)", "(slt.W 0 (add k 1))"], Nada);
    // Divisibilidad.
    mas("divide", Enteros, "(ult.W (mul x m) k)", "(eq.W (restou x kd) 0)", &[], Inverso);
    mas("no-divide", Enteros, "(ult.W k (mul x m))", "(not (eq.W (restou x kd) 0))", &[], Inverso);
    let p = "(add (mul x m) ks)";
    for (n, p, r) in [("divide-par", "(rotl (mul x m) j)".to_string(), "restou"), ("divide-s", p.into(), "restos"), ("divide-s-par", format!("(rotl {p} j)"), "restos")] {
        mas(n, Enteros, &format!("(ult.W {p} k)"), &format!("(eq.W ({r} x kd) 0)"), &[], Inverso);
        mas(&format!("no-{n}"), Enteros, &format!("(ult.W k {p})"), &format!("(not (eq.W ({r} x kd) 0))"), &[], Inverso);
    }
    // t/2^j más t sin sus j bits bajos: el cociente por 2^j + 1. Las reglas fijas juntan los dos sumandos.
    mas("cociente-y-alto", Enteros, "(add (shr x j) (and x k))", "(add (shr x j) (mul (shr x j) (shl 1 j)))", &["(eq.W k (neg (shl 1 j)))", "(ult.W j w)", "(slt.W 0 j)"], Nada);
    v
}

#[derive(Clone)]
pub struct Magica {
    pub regla: Regla,
    calculo: Calculo,
    w: u8,
    kd: Option<(Var, u8)>,
}
fn var(s: &str) -> Option<Var> {
    s.parse().ok()
}
impl Magica {
    /// Divisores posibles para unas constantes. No tienen por qué valer: decide la demostración.
    fn candidatos(&self, k: &FxHashMap<Var, u64>) -> Vec<u64> {
        let v = |n: &str| var(n).and_then(|x| k.get(&x).copied());
        let w = self.w as u32;
        let ancho = self.kd.map_or(self.w, |x| x.1);
        let (m, j, pre) = (v("?m").unwrap_or(0), v("?j").unwrap_or(0) as u32, v("?k").unwrap_or(0));
        let cerca = |a: u128, n: u32| -> Vec<u128> {
            match 1u128.checked_shl(n) {
                Some(p) if a > 0 => vec![p / a, p / a + 1],
                _ => vec![],
            }
        };
        match self.calculo {
            Nada => vec![0],
            Potencia => vec![1 << j.min(63)],
            Inverso if m & 1 == 1 => {
                // La rotación a la izquierda de j bits es a la derecha de W - j: los factores 2 del divisor.
                let o = (0..6).fold(m, |d, _| d.wrapping_mul(2u64.wrapping_sub(m.wrapping_mul(d)))) & masc(self.w);
                let s = if j == 0 { 0 } else { w.saturating_sub(j) };
                if o > 1 && o <= masc(self.w) >> s { vec![o << s] } else { vec![] }
            }
            Inverso => vec![],
            SinSigno { suma, base } => {
                let n = j + if base == Base::W { w } else { 0 } + suma as u32;
                let a = m as u128 + if suma { 1 << w } else { 0 };
                cerca(a, n).into_iter().filter_map(|d| d.checked_mul(1 << pre.min(63))).filter(|d| *d > 1 && *d <= masc(ancho) as u128).map(|d| d as u64).collect()
            }
            ConSigno { suma, neg } => {
                let a = signo(m, self.w) as i128 + ((suma as i128) << w);
                let n = w + j;
                cerca(a.unsigned_abs(), n)
                    .into_iter()
                    .filter(|d| *d > 1 && *d <= masc(self.w - 1) as u128)
                    .map(|d| if (a < 0) != neg { (d as u64).wrapping_neg() & masc(self.w) } else { d as u64 })
                    .collect()
            }
        }
    }
    /// Instancia demostrada del lado derecho para estas constantes, si la hay.
    /// Gasta de `a.queda`, una sola vez, lo que costó demostrarla la primera vez, aunque ya se conozca: así el resultado no
    /// depende de qué función se trate antes.
    pub fn demostrada(&self, k: &FxHashMap<Var, u64>, a: &mut Constantes) -> Option<Patron> {
        const POR_INSTANCIA: u64 = 100_000;
        static VISTAS: OnceLock<Mutex<FxHashMap<ClaveMagica, (Option<u64>, u64)>>> = OnceLock::new();
        let vistas = VISTAS.get_or_init(Default::default);
        let mut clave: Vec<(Var, u64)> = k.iter().map(|(a, b)| (*a, *b)).collect();
        clave.sort_unstable();
        let clave = (self.regla.nombre.clone(), clave);
        let poner = |d: u64| {
            let mut k = k.clone();
            if let Some((v, _)) = self.kd {
                k.insert(v, d);
            }
            k
        };
        let previa = vistas.lock().ok().and_then(|v| v.get(&clave).copied());
        if a.queda == 0 {
            return None;
        }
        let (d, coste) = match previa {
            Some(d) => d,
            None => {
                let mut resto = POR_INSTANCIA;
                let d = self.candidatos(k).into_iter().find(|d| {
                    let k = poner(*d);
                    let r = Regla {
                        izq: fijar(&self.regla.izq, &k, &self.regla.vars),
                        der: fijar(&self.regla.der, &k, &self.regla.vars),
                        cond: vec![],
                        ..self.regla.clone()
                    };
                    probar_hasta(&r, 2_000, &mut resto) == Ok(Veredicto::Demostrado)
                });
                if let Ok(mut v) = vistas.lock() {
                    v.insert(clave.clone(), (d, POR_INSTANCIA - resto));
                }
                (d, POR_INSTANCIA - resto)
            }
        };
        if a.queda != u64::MAX && a.cobradas.insert(clave) {
            a.queda = a.queda.saturating_sub(coste);
        }
        d.map(|d| fijar(&self.regla.der, &poner(d), &self.regla.vars))
    }
}
/// Demuestra una regla con todas sus variables libres, bajo sus condiciones. El límite es de conflictos, no
/// de reloj, para que el resultado sea siempre el mismo.
pub fn probar(r: &Regla, conflictos: u64) -> Result<Veredicto, String> {
    probar_hasta(r, conflictos, &mut { u64::MAX })
}
fn probar_hasta(r: &Regla, conflictos: u64, queda: &mut u64) -> Result<Veredicto, String> {
    let mut g = Grafo::default();
    let mut ef = vec![];
    let vars = r.vars.iter().map(|(v, w)| (*v, g.tmp(*w).1)).collect();
    let mut s = Salida { g: &mut g, ef: &mut ef };
    let (a, b) = (s.patron(&r.izq, &vars), s.patron(&r.der, &vars));
    let cond: Vec<_> = r.cond.iter().map(|c| s.patron(c, &vars)).collect();
    if a == b {
        return Ok(Veredicto::Demostrado);
    }
    lev_logica::demostrar_hasta(&g, a, b, &cond, &ef, conflictos, queda).map_err(|e| e.0)
}

struct AplicaMagica(Magica, Vec<Var>);
impl egg::Applier<E, Constantes> for AplicaMagica {
    fn apply_one(&self, g: &mut GrafoE, clase: Id, s: &Subst, ast: Option<&egg::PatternAst<E>>, regla: Symbol) -> Vec<Id> {
        let Some(k) = constantes(g, s, &self.1) else { return vec![] };
        if !self.0.regla.cond.iter().all(|c| valor(c, &k) == Some(1)) {
            return vec![];
        }
        let Some(d) = self.0.demostrada(&k, &mut g.analysis) else { return vec![] };
        Pattern::new(d).apply_one(g, clase, s, ast, regla)
    }
}

pub fn todas() -> &'static [Magica] {
    static R: OnceLock<Vec<Magica>> = OnceLock::new();
    R.get_or_init(|| {
        let mut v = vec![];
        for (n, a, i, d, c, calculo) in filas() {
            for an in a.lista() {
                let Ok(regla) = instanciar_en(&n, an, &i, &d, &c) else { continue };
                let kd = regla.vars.iter().find(|x| Some(x.0) == var("?kd")).copied();
                v.push(Magica { regla, calculo, w: an.0, kd });
            }
        }
        v
    })
}
pub fn compiladas() -> &'static [Rewrite<E, Constantes>] {
    static R: OnceLock<Vec<Rewrite<E, Constantes>>> = OnceLock::new();
    R.get_or_init(|| {
        todas()
            .iter()
            .filter_map(|m| {
                let izq = Pattern::new(m.regla.izq.clone());
                let fijas = izq.vars().into_iter().filter(|v| es_constante(*v)).collect();
                Rewrite::new(m.regla.nombre.clone(), izq, AplicaMagica(m.clone(), fijas)).ok()
            })
            .collect()
    })
}
