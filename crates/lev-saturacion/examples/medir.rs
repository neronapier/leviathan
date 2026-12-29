//! Mide la saturación sobre funciones reales frente a la simplificación actual del núcleo.
//! Uso: medir ELF [cuántas funciones] [ELF cuyos símbolos se excluyen]. LEV_VER=n muestra n ejemplos de mejora y todos
//! los empeoramientos; LEV_PESOS=a,b,... cambia el coste, para ajustarlo; LEV_ITER, LEV_NODOS y LEV_TROZO, los límites.
use lev_nucleo::{emular::{self, Evaluador}, func::*, ir::*, programa};
use lev_saturacion::{Informe, Opciones, coste::Pesos, escribir::{Medida, Texto}, saturar};
use object::{Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::sync::RwLock;
use std::time::Instant;

#[derive(Default)]
struct Prog {
    secc: Vec<(u64, Vec<u8>, bool, bool)>,
    func: BTreeMap<u64, String>,
    firmas: RwLock<FxHashMap<u64, Firma>>,
    exigidos: RwLock<FxHashMap<u64, Ret>>,
}
impl Prog {
    fn abrir(ruta: &str) -> Prog {
        let datos = std::fs::read(ruta).expect("no se puede leer");
        let o = object::File::parse(&*datos).expect("no es un ELF");
        let secc = o.sections().filter(|s| s.address() != 0 && s.kind() != SectionKind::UninitializedData).map(|s| {
            (s.address(), s.data().unwrap_or(&[]).to_vec(), s.kind() == SectionKind::Text, matches!(s.kind(), SectionKind::ReadOnlyData | SectionKind::ReadOnlyString))
        }).collect();
        let func = o.symbols().filter(|s| s.kind() == SymbolKind::Text && s.size() > 0 && !s.name().is_ok_and(|n| n.contains(".cold"))).map(|s| (s.address(), s.name().unwrap_or("").to_string())).collect();
        Prog { secc, func, ..Default::default() }
    }
}
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> {
        self.secc.iter().find(|s| s.2 && d >= s.0 && d < s.0 + s.1.len() as u64).map(|s| &s.1[(d - s.0) as usize..])
    }
    fn es_funcion(&self, d: u64) -> bool {
        self.func.contains_key(&d)
    }
    fn firma(&self, d: u64) -> Option<Firma> {
        self.firmas.read().unwrap().get(&d).cloned()
    }
    fn importada(&self, _: u64) -> Option<Firma> {
        None
    }
    fn constante(&self, d: u64, w: u8) -> Option<u64> {
        let s = self.secc.iter().find(|s| s.3 && d >= s.0 && d < s.0 + s.1.len() as u64)?;
        let b = s.1.get((d - s.0) as usize..)?.get(..w as usize / 8)?;
        Some(b.iter().rev().fold(0, |a, x| a << 8 | *x as u64))
    }
    fn convenio(&self) -> &'static lev_nucleo::convenio::Convenio {
        &lev_nucleo::convenio::SYSV
    }
    fn retorno_exigido(&self, d: u64) -> Option<Ret> {
        self.exigidos.read().unwrap().get(&d).copied()
    }
}
/// Expresiones que usa la función: direcciones, valores, condiciones y lo que llega a cada phi.
fn raices(f: &Func) -> Vec<Id> {
    let mut v: Vec<Id> = f.b.iter().flat_map(|b| b.ef.iter().flat_map(|e| e.1.usa()).chain(b.fin.usa())).collect();
    v.extend(f.phis.values().flat_map(|p| p.args.iter().copied()));
    v.sort_unstable();
    v.dedup();
    v.retain(|i| !matches!(f.g.n(*i), Nodo::Const(_) | Nodo::Reg(_) | Nodo::Tmp(_) | Nodo::Phi(_) | Nodo::Indef(_)));
    v
}
fn nodos(g: &Grafo, ef: &[Efecto], raices: &[Id]) -> usize {
    let div: FxHashMap<u32, (Id, Id)> = ef.iter().flat_map(|e| if let Efecto::Dividir { q, r, lo, d, .. } = *e { vec![(q, (lo, d)), (r, (lo, d))] } else { vec![] }).collect();
    let mut visto = FxHashSet::default();
    let mut pila = raices.to_vec();
    while let Some(i) = pila.pop() {
        if visto.insert(i) {
            match g.n(i) {
                Nodo::Un(_, a) => pila.push(a),
                Nodo::Bin(_, a, b) => pila.extend([a, b]),
                Nodo::Si(c, a, b) => pila.extend([c, a, b]),
                Nodo::Tmp(t) => pila.extend(div.get(&t).into_iter().flat_map(|d| [d.0, d.1])),
                _ => {}
            }
        }
    }
    visto.len()
}
#[derive(Default)]
struct Fila {
    nombre: String,
    ms: f64,
    antes: Medida,
    despues: Medida,
    dag: (usize, usize),
    raices: usize,
    cambian: usize,
    /// Raíces cuyo texto crece, y cuánto.
    peor: Vec<(u64, String)>,
    peor_opacos: usize,
    opacas: Vec<String>,
    muestras: Vec<(i64, String)>,
    malas: usize,
    inf: Informe,
}
fn env(n: &str) -> Option<usize> {
    std::env::var(n).ok()?.parse().ok()
}
fn mide(p: &Prog, d: u64, op: &Opciones) -> Option<Fila> {
    let mut f = programa::construir_seguro(p, d).ok()?;
    let rs = raices(&f);
    let previos = f.g.tmps;
    let t = Instant::now();
    let r = saturar(&mut f.g, &rs, op);
    let mut x = Fila { nombre: p.func[&d].clone(), ms: t.elapsed().as_secs_f64() * 1e3, raices: rs.len(), ..Default::default() };
    x.dag = (nodos(&f.g, &[], &rs), nodos(&f.g, &r.divisiones, &r.raices));
    let (mut ta, mut tb) = (Texto::nuevo(&f.g, &[]), Texto::nuevo(&f.g, &r.divisiones));
    ta.direcciones = p.secc.iter().map(|s| s.0).min().unwrap_or(0)..p.secc.iter().map(|s| s.0 + s.1.len() as u64).max().unwrap_or(0) + 0x10000;
    tb.direcciones = ta.direcciones.clone();
    for (a, b) in rs.iter().zip(&r.raices) {
        let (ma, mb) = (ta.medir(*a), tb.medir(*b));
        for (s, m) in [(&mut x.antes, ma), (&mut x.despues, mb)] {
            // Las expresiones muy compartidas crecen sin medida al escribirlas en árbol: se acotan para no dominar la suma.
            s.simbolos += m.simbolos.min(2_000);
            s.opacos += m.opacos.min(200);
        }
        if mb.opacos > 0 {
            x.opacas.push(tb.texto(*b, 14));
        }
        if a == b {
            continue;
        }
        x.cambian += 1;
        let texto = || format!("{}\n        => {}", ta.texto(*a, 14), tb.texto(*b, 14));
        if mb.simbolos > ma.simbolos {
            x.peor.push((mb.simbolos - ma.simbolos, texto()));
        }
        x.peor_opacos += (mb.opacos > ma.opacos) as usize;
        x.muestras.push((ma.simbolos as i64 - mb.simbolos as i64, texto()));
        x.malas += (f.g.w(*a) != f.g.w(*b)) as usize;
    }
    // El conjunto ya cosido se ejecuta con valores al azar, además de estar demostrado trozo a trozo.
    let mut s = d | 1;
    for k in 0..12u64 {
        let mut azar = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            match s >> 61 { 0 => s & 0xff, 1 => (s & 0xff).wrapping_neg(), 2 => 1 << (s & 63), _ => s.wrapping_mul(0x9e37_79b9_7f4a_7c15) }
        };
        let regs: Vec<u64> = (0..Reg::TOTAL).map(|_| azar()).collect();
        let mut e = Evaluador::nuevo(&f.g, &regs);
        e.indef = azar();
        for t in 0..previos {
            e.tmps.insert(t, azar());
        }
        for q in &r.divisiones {
            let Efecto::Dividir { q, r, w, signo, hi, lo, d } = *q else { continue };
            let (hi, lo, d) = (e.valor(hi), e.valor(lo), e.valor(d));
            let Some((a, b)) = emular::dividir(hi, lo, d, w, signo) else { x.malas += 1; continue };
            e.tmps.insert(q, a);
            e.tmps.insert(r, b);
        }
        x.malas += rs.iter().zip(&r.raices).filter(|(a, b)| a != b && e.valor(**a) != e.valor(**b)).count();
        let _ = k;
    }
    x.inf = r.informe;
    Some(x)
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let p = Prog::abrir(&a[1]);
    let cuantas: usize = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(usize::MAX);
    let fuera: FxHashSet<String> = a.get(3).map(|r| Prog::abrir(r).func.into_values().collect()).unwrap_or_default();
    let mut op = Opciones::default();
    if let Ok(v) = std::env::var("LEV_PESOS") {
        let v: Vec<u32> = v.split(',').map(|x| x.parse().unwrap()).collect();
        op.pesos = Pesos { hoja: v[0], aritmetica: v[1], bits: v[2], desplaza: v[3], extension: v[4], eleccion: v[5], alta: v[6], constante_rara: v[7], mezcla: v[8] };
    }
    op.iteraciones = env("LEV_ITER").unwrap_or(op.iteraciones);
    op.nodos = env("LEV_NODOS").unwrap_or(op.nodos);
    op.trozo = env("LEV_TROZO").unwrap_or(op.trozo);
    op.comprobar = env("LEV_SIN_COMPROBAR").is_none();
    op.mba = env("LEV_SIN_MBA").is_none();
    op.magia = env("LEV_SIN_MAGIA").is_none();
    rayon::ThreadPoolBuilder::new().num_threads(4).stack_size(64 << 20).build_global().unwrap();
    // Muestra fija: orden por una dispersión de la dirección.
    let mut dirs: Vec<u64> = p.func.iter().filter(|f| !fuera.contains(f.1)).map(|f| *f.0).collect();
    dirs.sort_by_key(|d| d.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(17));
    dirs.truncate(cuantas);
    dirs.sort_unstable();
    std::panic::set_hook(Box::new(|_| {}));
    programa::estabilizar(&p, &dirs, |d| format!("f{d:x}"), &p.firmas, &p.exigidos);
    let t = Instant::now();
    let v: Vec<Fila> = dirs.par_iter().filter_map(|d| mide(&p, *d, &op)).collect();
    let s = |f: &dyn Fn(&Fila) -> u64| v.iter().map(f).sum::<u64>();
    let pc = |a: u64, b: u64| if a == 0 { 0.0 } else { (b as f64 / a as f64 - 1.0) * 100.0 };
    let (sa, sd) = (s(&|x| x.antes.simbolos), s(&|x| x.despues.simbolos));
    let (oa, od) = (s(&|x| x.antes.opacos), s(&|x| x.despues.opacos));
    let (da, dd) = (s(&|x| x.dag.0 as u64), s(&|x| x.dag.1 as u64));
    println!("{}: {} de {} funciones, {} expresiones, {} cambian", a[1].rsplit('/').next().unwrap(), v.len(), dirs.len(), s(&|x| x.raices as u64), s(&|x| x.cambian as u64));
    println!("  símbolos {sa} -> {sd} ({:+.1} %); opacos {oa} -> {od} ({:+.1} %); nodos distintos {da} -> {dd} ({:+.1} %)", pc(sa, sd), pc(oa, od), pc(da, dd));
    println!("  empeoran: {} expresiones en símbolos (suma {}), {} en opacos, {} funciones en nodos", s(&|x| x.peor.len() as u64), s(&|x| x.peor.iter().map(|y| y.0).sum()), s(&|x| x.peor_opacos as u64), s(&|x| (x.dag.1 > x.dag.0) as u64));
    let mut ms: Vec<f64> = v.iter().map(|x| x.ms).collect();
    ms.sort_by(f64::total_cmp);
    let q = |f: f64| ms.get((ms.len() as f64 * f) as usize).or(ms.last()).copied().unwrap_or(0.0);
    println!("  tiempo por función: mediana {:.0} ms, p90 {:.0}, p99 {:.0}, máximo {:.0}; pared {:.1} s", q(0.5), q(0.9), q(0.99), q(1.0), t.elapsed().as_secs_f64());
    println!("  trozos {}, mejorados {}, cortados por límite {}, sin demostrar {}, errores {}, distintas al ejecutar {}", s(&|x| x.inf.trozos as u64), s(&|x| x.inf.mejorados as u64), s(&|x| x.inf.cortados as u64), s(&|x| x.inf.sin_demostrar as u64), s(&|x| x.inf.errores.len() as u64), s(&|x| x.malas as u64));
    for x in &v {
        x.inf.errores.iter().for_each(|e| println!("  ERROR {}: {e}", x.nombre));
    }
    if let Some(n) = env("LEV_LENTAS") {
        let mut l: Vec<_> = v.iter().map(|x| (x.ms, &x.nombre)).collect();
        l.sort_by(|a, b| b.0.total_cmp(&a.0));
        l.iter().take(n).for_each(|x| println!("  LENTA {:.0} ms {}", x.0, x.1));
    }
    if let Some(n) = env("LEV_CRECEN") {
        let mut l: Vec<_> = v.iter().map(|x| (x.dag.1 as i64 - x.dag.0 as i64, x.dag, &x.nombre)).collect();
        l.sort_by_key(|x| -x.0);
        l.iter().take(n).for_each(|x| println!("  CRECE {:+} {:?} {}", x.0, x.1, x.2));
    }
    if let Some(n) = env("LEV_VER") {
        let corta = |t: &str| t.chars().take(900).collect::<String>();
        let mut peor: Vec<_> = v.iter().flat_map(|x| x.peor.iter().map(|p| (p.0, &x.nombre, &p.1))).collect();
        peor.sort();
        peor.iter().rev().take(n).for_each(|p| println!("  PEOR +{} {}: {}", p.0, p.1, corta(p.2)));
        let mut o: Vec<_> = v.iter().flat_map(|x| x.opacas.iter().map(|t| (t.len(), &x.nombre, t))).collect();
        o.sort();
        o.iter().step_by((o.len() / n.max(1)).max(1)).for_each(|p| println!("  OPACA {}: {}", p.1, corta(p.2)));
        let mut m: Vec<_> = v.iter().flat_map(|x| x.muestras.iter().map(|p| (p.0, &x.nombre, &p.1))).collect();
        m.sort_by_key(|x| x.2.len());
        let paso = (m.len() / n.max(1)).max(1);
        m.iter().step_by(paso).for_each(|p| println!("  -{} {}: {}", p.0, p.1, corta(p.2)));
    }
}
