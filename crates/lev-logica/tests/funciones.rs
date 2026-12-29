//! Nivel N3 con funciones compiladas de verdad, y con su C estropeado a propósito.
//! LEV_PROGRAMAS: ELF separados por `:` (medida); LEV_MUTANTES: cuántos por función demostrada; LEV_SOLO.
#[path = "../../lev-nucleo/tests/comun/mod.rs"]
mod comun;
mod mutar;
mod util;
use comun::Prog;
use lev_logica::funciones::{Alcance, Esfuerzo, Prueba, demostrar_funcion};
use lev_nucleo::{c::{FuncionC, S}, func::*, programa::*, verificar::{self, comparar_con}};
use mutar::mutante;
use util::*;
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Instant;

/// ¿Encuentra el verificador por ejecución una diferencia?
fn difiere(p: &Prog, d: u64, f: &Func, c: &FuncionC) -> Option<String> {
    comparar_con(p, d, f, c, verificar::Esfuerzo { casos: 4000, trabajo: 4_000_000, semilla: 77 }).dif
}
#[derive(Default, Debug)]
struct Cuenta {
    rechazados: usize,
    equivalentes: usize,
    invalidos: usize,
    iguales: usize,
    /// De los que cambian llamadas y de los que cambian bucles: rechazados y equivalentes.
    llamadas: [usize; 2],
    bucles: [usize; 2],
}
/// 1 si el cambio es de una llamada, 2 si es de un bucle, 0 si es de una expresión.
fn clase(que: &str) -> usize {
    if ["borra Llama", "adelanta Llama", "repite una", "llama a otra", "cambia de orden"].iter().any(|x| que.starts_with(x)) { 1 }
    else if ["cambia Mientras", "cambia Hasta", "cambia Para", "cambia Rompe", "cambia Continua", "mete en", "saca del"].iter().any(|x| que.starts_with(x)) { 2 } else { 0 }
}

/// Ningún C estropeado puede quedar demostrado si la ejecución lo distingue del original.
fn mutantes(p: &Prog, d: u64, f: &Func, c: &FuncionC, tope: usize, malos: &mut Vec<String>) -> Cuenta {
    // Todos los que cambian llamadas o bucles, hasta el tope, y otros tantos de los demás, repartidos.
    let todos: Vec<(FuncionC, String)> = (0..).map_while(|n| mutante(c, n)).collect();
    let (otros, mios): (Vec<_>, Vec<_>) = todos.into_iter().partition(|m| clase(&m.1) == 0);
    let reparte = |v: Vec<(FuncionC, String)>| { let (n, q) = (v.len(), v.len().min(tope)); v.into_iter().enumerate().filter(move |(k, _)| q > 0 && (k * q) / n != ((k + 1) * q) / n).map(|x| x.1) };
    let (mut r, texto) = (Cuenta::default(), c.escribir());
    for (g, que) in reparte(otros).chain(reparte(mios)) {
        // El signo de `<`, `>>` o `/` sale de los tipos de los operandos: cambiar solo la anotación del árbol no
        // cambia el programa.
        if g.escribir() == texto {
            r.iguales += 1;
            continue;
        }
        match catch_unwind(AssertUnwindSafe(|| demostrar_funcion(p, f, &g, esfuerzo()))) {
            Err(_) => malos.push(format!("{}: PÁNICO con {que:.200}", p.func[&d])),
            Ok(Err(_)) => { r.rechazados += 1; match clase(&que) { 1 => r.llamadas[0] += 1, 2 => r.bucles[0] += 1, _ => {} } }
            Ok(Ok(_)) => match catch_unwind(AssertUnwindSafe(|| difiere(p, d, f, &g))) {
                Err(_) => r.invalidos += 1,
                Ok(Some(x)) => malos.push(format!("{}: ESCAPA {que:.200} :: {x:.200}", p.func[&d])),
                Ok(None) => { r.equivalentes += 1; match clase(&que) { 1 => r.llamadas[1] += 1, 2 => r.bucles[1] += 1, _ => {} } if std::env::var("LEV_LISTA").is_ok() { println!("  equivalente {}: {que:.200}", p.func[&d]) } }
            },
        }
    }
    r
}

#[test]
fn demuestra_y_rechaza() {
    let mut fallos = vec![];
    let mut hay = false;
    for (para, o) in [Para::SysV, Para::Win64, Para::Arm64].into_iter().flat_map(|p| ["-O0", "-O2"].map(|o| (p, o))) {
        let Some(ruta) = compila(para, o) else { continue };
        hay = true;
        let (p, fs) = abre(&ruta);
        let fuente = include_str!("funciones.c");
        let mias: Vec<_> = fs.iter().filter(|x| fuente.contains(&format!(" {}(", p.func[&x.0]))).collect();
        // Ninguna función del fuente se queda fuera por no poder recuperarse.
        let faltan: Vec<_> = p.func.iter().filter(|x| fuente.contains(&format!(" {}(", x.1)) && !mias.iter().any(|m| m.0 == *x.0)).map(|x| x.1).collect();
        assert!(faltan.is_empty(), "no se recuperan {faltan:?}");
        assert!(mias.len() >= 47, "solo {} funciones", mias.len());
        let r: Vec<_> = mias.par_iter().map(|(d, f, c)| {
            let n = &p.func[d];
            let r = demostrar_funcion(&p, f, c, esfuerzo());
            let mut malos = vec![];
            // Con dudas al recuperarla no se demuestra nunca. En ARM64 dividir entre cero da cero y no falla.
            let debe = f.dudas.is_empty() && (!n.starts_with("no_") || para == Para::Arm64 && n == "no_entre_cero");
            // Rechazos de más ya conocidos en ARM64, que no está activo: no son un error de la demostración, pero constan.
            let conocido = para == Para::Arm64 && (n == "mcd" || o == "-O2" && ["suma_n", "copia", "hash", "anidado"].contains(&n.as_str()));
            if r.is_err() && debe && conocido {
                println!("{para:?} {o} {n}: sin demostrar: {}", r.as_ref().unwrap_err());
            } else if r.is_ok() != debe {
                malos.push(format!("{para:?} {o} {n}: {r:?}\n{}", c.escribir()));
            }
            let k = if r.is_ok() { mutantes(&p, *d, f, c, 60, &mut malos) } else { Cuenta::default() };
            (malos, k)
        }).collect();
        let (a, b): (usize, usize) = r.iter().map(|x| (x.1.rechazados, x.1.equivalentes)).fold((0, 0), |s, x| (s.0 + x.0, s.1 + x.1));
        println!("{para:?} {o}: mutantes rechazados {a}, demostrados y sin diferencia observada {b}");
        assert!(a > 150, "pocos mutantes");
        fallos.extend(r.into_iter().flat_map(|x| x.0));
    }
    assert!(hay, "hace falta gcc para esta prueba");
    assert!(fallos.is_empty(), "{}", fallos.join("\n"));
}

/// Las ampliaciones de N3 no se activan sin querer: cambiar esto exige antes sus mutantes y una revisión a mano.
#[test]
fn nada_sin_probar_esta_activo() {
    let nada = Alcance { llamadas: false, bucles: false, arm64: false };
    assert_eq!(Alcance::default(), nada);
    assert_eq!(Esfuerzo::default().alcance, nada);
    for (para, motivos) in [(Para::SysV, &[("llama", "hace llamadas"), ("mcd", "tiene bucles")][..]), (Para::Arm64, &[("suma", "arquitectura")][..])] {
        let Some(ruta) = compila(para, "-O2") else { continue };
        let (p, fs) = abre(&ruta);
        for (n, motivo) in motivos {
            let (_, f, c) = fs.iter().find(|x| p.func[&x.0] == *n).unwrap();
            let r = demostrar_funcion(&p, f, c, Esfuerzo::default());
            assert!(r.as_ref().is_err_and(|e| e.contains(motivo)), "{n}: {r:?}");
            assert!(demostrar_funcion(&p, f, c, Esfuerzo { alcance: Alcance::TODO, ..Default::default() }).is_ok(), "{n}: el caso no prueba nada");
        }
    }
}
/// El mismo programa, diciendo que es de otra arquitectura.
struct Otra<'a>(&'a Prog, &'static lev_nucleo::convenio::Convenio);
impl Entorno for Otra<'_> {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.0.codigo(d) }
    fn es_funcion(&self, d: u64) -> bool { self.0.es_funcion(d) }
    fn firma(&self, d: u64) -> Option<Firma> { self.0.firma(d) }
    fn importada(&self, d: u64) -> Option<Firma> { self.0.importada(d) }
    fn constante(&self, d: u64, w: u8) -> Option<u64> { self.0.constante(d, w) }
    fn convenio(&self) -> &'static lev_nucleo::convenio::Convenio { self.1 }
}
/// Una función de 32 bits no se puede leer como si fuera de 64: aunque el resto cuadre, no hay N3.
#[test]
fn otra_arquitectura_no_vale() {
    let Some(ruta) = compila(Para::SysV, "-O2") else { panic!("hace falta gcc para esta prueba") };
    let (p, fs) = abre(&ruta);
    for (_, f, c) in fs.iter().filter(|x| p.func[&x.0] == "suma" || p.func[&x.0] == "maximo") {
        let todo = Esfuerzo { alcance: Alcance::TODO, ..Default::default() };
        assert!(demostrar_funcion(&p, f, c, todo).is_ok());
        let r = demostrar_funcion(&Otra(&p, &lev_nucleo::convenio::X86), f, c, todo);
        assert!(r.as_ref().is_err_and(|e| e.contains("arquitectura")), "{r:?}");
    }
}
/// Una función real con un salto por tabla sin recuperar, si está la muestra (LEV_SALTO=programa:función). El caso
/// propio está en `reglas_que_descartan`.
#[test]
#[ignore = "necesita LEV_SALTO"]
fn salto_por_tabla_sin_recuperar() {
    let v = std::env::var("LEV_SALTO").unwrap();
    let (ruta, nombre) = v.rsplit_once(':').unwrap();
    let (p, fs) = abre(ruta);
    let (d, f, c) = fs.iter().find(|x| p.func[&x.0] == nombre).expect("no se recupera");
    println!("{d:x} {:?}\n{}", demostrar_funcion(&p, f, c, esfuerzo()).map(|_| ()), c.escribir().contains("__builtin_trap()"));
    assert!(demostrar_funcion(&p, f, c, esfuerzo()).is_err_and(|e| e.contains("saltos sin resolver")));
}
/// Reglas que descartan N3 aunque todas las igualdades salgan: el mismo caso, sin lo que la regla mira, se demuestra.
#[test]
fn reglas_que_descartan() {
    let Some(ruta) = compila(Para::SysV, "-O0") else { panic!("hace falta gcc para esta prueba") };
    let (p, fs) = abre(&ruta);
    let toma = |n: &str| fs.iter().find(|x| p.func[&x.0] == n).unwrap();
    let falla = |f: &Func, c: &FuncionC, motivo: &str| {
        let r = demostrar_funcion(&p, f, c, Esfuerzo::default());
        assert!(r.as_ref().is_err_and(|e| e.contains(motivo)), "se esperaba «{motivo}»: {r:?}\n{}", c.escribir());
    };
    let (d, f, c) = toma("maximo");
    assert!(demostrar_funcion(&p, f, c, Esfuerzo::default()).is_ok());
    let mut g = construir_seguro(&p, *d).unwrap();
    g.dudas.insert("algo sin aclarar".into());
    falla(&g, c, "dudas");
    let mut g = construir_seguro(&p, *d).unwrap();
    let k = g.g.k(0, 64);
    g.b.last_mut().unwrap().fin = FinB::Indirecto { a: k, sp: k };
    falla(&g, c, "saltos sin resolver");
    // Una trampa a la que no se llega: no cambia nada, pero no salió del original.
    let mut t = c.clone();
    t.cuerpo.push(S::Trampa);
    falla(f, &t, "se detiene");
    let (_, f, c) = toma("trampa_a_veces");
    assert!(demostrar_funcion(&p, f, c, Esfuerzo::default()).is_ok(), "{}", c.escribir());
    let mut t = c.clone();
    t.cuerpo.push(S::Trampa);
    falla(f, &t, "se detiene");
    for n in ["no_nula", "no_entre_cero", "no_trampa"] {
        let (_, f, c) = toma(n);
        falla(f, c, "falla con cualquier entrada");
    }
}

#[test]
#[ignore = "medida, no comprobación"]
fn medida() {
    let tope = std::env::var("LEV_MUTANTES").ok().and_then(|x| x.parse().ok()).unwrap_or(0);
    for ruta in std::env::var("LEV_PROGRAMAS").expect("LEV_PROGRAMAS").split(':') {
        let (p, fs) = abre(ruta);
        let t = Instant::now();
        let rs: Vec<(Result<Prueba, String>, f64)> = fs.par_iter().map(|(_, f, c)| {
            let t = Instant::now();
            (catch_unwind(AssertUnwindSafe(|| demostrar_funcion(&p, f, c, esfuerzo()))).unwrap_or_else(|_| Err("PÁNICO".into())), t.elapsed().as_secs_f64())
        }).collect();
        let mut m: BTreeMap<String, usize> = BTreeMap::new();
        for ((d, ..), (r, t)) in fs.iter().zip(&rs) {
            if let Err(e) = r {
                *m.entry(e.split(" en 0x").next().unwrap().into()).or_default() += 1;
                if std::env::var("LEV_LISTA").is_ok() && !e.contains("bucles") && !e.contains("llamadas") { println!("  {} ({t:.2} s): {e}", p.func[d]) }
            }
        }
        // Lo que cuentan las cifras es sobre el total; aparte, qué clase de función es cada una de las demostradas.
        let mut clases = [0usize; 4];
        for ((_, _, c), _) in fs.iter().zip(&rs).filter(|x| x.1.0.is_ok()) {
            let t = format!("{:?}", c.cuerpo);
            clases[t.contains("Llama {") as usize + 2 * ["Mientras(", "Hasta(", "Bucle(", "Para("].iter().any(|x| t.contains(x)) as usize] += 1;
        }
        println!("  demostradas sin llamadas ni bucles {}, con llamadas {}, con bucles {}, con las dos cosas {}", clases[0], clases[1], clases[2], clases[3]);
        let bien = rs.iter().filter(|r| r.0.is_ok()).count();
        let fuera = m.iter().filter(|x| x.0.contains("bucles") || x.0.contains("llamadas") || x.0.contains("saltos calculados")).map(|x| x.1).sum::<usize>();
        println!("{}: {} funciones, {fuera} con bucles, llamadas o saltos calculados; demostradas {bien} de {}; {:.1?} ({:.0} s de hilo, máximo {:.1} s)", ruta.rsplit('/').next().unwrap(), fs.len(), fs.len() - fuera,
            t.elapsed(), rs.iter().map(|r| r.1).sum::<f64>(), rs.iter().map(|r| r.1).fold(0.0, f64::max));
        let mut m: Vec<_> = m.into_iter().collect();
        m.sort_by_key(|x| std::cmp::Reverse(x.1));
        m.iter().for_each(|x| println!("    {:5} {}", x.1, x.0));
        // Lo demostrado no puede tener diferencias al ejecutarlo.
        let malas: Vec<String> = fs.par_iter().zip(&rs).filter(|x| x.1.0.is_ok()).filter_map(|((d, f, c), _)| difiere(&p, *d, f, c).map(|x| format!("{}: {x:.200}", p.func[d]))).collect();
        assert!(malas.is_empty(), "{malas:?}");
        if tope > 0 {
            let r: Vec<_> = fs.par_iter().zip(&rs).filter(|x| x.1.0.is_ok()).map(|((d, f, c), _)| { let mut v = vec![]; (mutantes(&p, *d, f, c, tope, &mut v), v) }).collect();
            let s = |g: fn(&Cuenta) -> usize| r.iter().map(|x| g(&x.0)).sum::<usize>();
            println!("  mutantes: rechazados {}, equivalentes al ejecutar {}, inválidos {}, escapan {}, mismo texto {}", s(|c| c.rechazados), s(|c| c.equivalentes), s(|c| c.invalidos), r.iter().map(|x| x.1.len()).sum::<usize>(), s(|c| c.iguales));
            println!("  de ellos (rechazados, equivalentes): llamadas {:?}, bucles {:?}", [s(|c| c.llamadas[0]), s(|c| c.llamadas[1])], [s(|c| c.bucles[0]), s(|c| c.bucles[1])]);
            r.iter().flat_map(|x| &x.1).for_each(|x| println!("    {x}"));
        }
    }
}
