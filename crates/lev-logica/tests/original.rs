//! La demostración depende de las instrucciones de verdad: si se estropea el original y no el C, tiene que fallar; y no
//! vale leer el código de una arquitectura como si fuera de otra.
//! LEV_PROGRAMAS: programas además de las funciones de muestra; LEV_MUTANTES: por función.
#[path = "../../lev-nucleo/tests/comun/mod.rs"]
mod comun;
mod crudo;
mod util;
use crudo::*;
use comun::Prog;
use lev_logica::funciones::{Alcance, Esfuerzo, demostrar_funcion};
use lev_nucleo::{c::FuncionC, convenio::*, func::*, generar::*, programa::*, verificar::{self, Imagen, comparar_con}};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use util::*;

/// Un programa con unos bytes cambiados.
struct Parche<'a> { p: &'a Prog, ini: u64, bytes: Vec<u8> }
impl Entorno for Parche<'_> {
    fn codigo(&self, d: u64) -> Option<&[u8]> {
        if d >= self.ini && d < self.ini + self.bytes.len() as u64 { Some(&self.bytes[(d - self.ini) as usize..]) } else { self.p.codigo(d) }
    }
    fn es_funcion(&self, d: u64) -> bool { self.p.es_funcion(d) }
    fn firma(&self, d: u64) -> Option<Firma> { self.p.firma(d) }
    fn importada(&self, d: u64) -> Option<Firma> { Entorno::importada(self.p, d) }
    fn constante(&self, d: u64, w: u8) -> Option<u64> { self.p.constante(d, w) }
    fn convenio(&self) -> &'static Convenio { self.p.convenio() }
    fn retorno_exigido(&self, d: u64) -> Option<Ret> { self.p.retorno_exigido(d) }
}
impl Imagen for Parche<'_> {
    fn byte(&self, d: u64) -> Option<u8> {
        if d >= self.ini && d < self.ini + self.bytes.len() as u64 { Some(self.bytes[(d - self.ini) as usize]) } else { self.p.byte(d) }
    }
    fn es_ranura(&self, d: u64) -> bool { self.p.es_ranura(d) }
}
#[derive(Default, Debug)]
struct Cuenta { no_se_recupera: usize, otra_firma: usize, rechazados: usize, sin_decidir: usize, equivalentes: usize, mismas: usize }

fn estropea(p: &Prog, d: u64, f: &Func, c: &FuncionC, tope: usize) -> (Cuenta, Vec<String>) {
    let (mut n, mut mal) = (Cuenta::default(), vec![]);
    let Some((ult, i)) = f.instrucciones.last_key_value() else { return (n, mal) };
    let (ini, fin) = (*f.instrucciones.keys().next().unwrap(), ult + i.len() as u64);
    let bytes: Vec<u64> = f.instrucciones.iter().flat_map(|(d, i)| (0..i.len() as u64).map(move |k| d + k)).collect();
    let mut z = d;
    for _ in 0..tope {
        let mut azar = || { z = z.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f); z >> 33 };
        let (a, m) = (bytes[(azar() % bytes.len() as u64) as usize], if azar() % 2 == 0 { 1u8 << (azar() % 8) } else { 1 + (azar() % 255) as u8 });
        // Detrás de la función queda lo que hubiera.
        let mut b = p.codigo(ini).unwrap().to_vec();
        b.truncate((fin - ini) as usize + 64);
        b[(a - ini) as usize] ^= m;
        let q = Parche { p, ini, bytes: b };
        let que = format!("{} {a:x} ^ {m:02x}", p.func[&d]);
        let Ok(g) = construir_seguro(&q, d) else { n.no_se_recupera += 1; continue };
        if format!("{:?}", g.instrucciones) == format!("{:?}", f.instrucciones) {
            n.mismas += 1;
            continue;
        }
        if g.parametros() != f.parametros() || g.ret != f.ret { n.otra_firma += 1; }
        match catch_unwind(AssertUnwindSafe(|| demostrar_funcion(&q, &g, c, esfuerzo()))) {
            Err(_) => mal.push(format!("PÁNICO {que}")),
            Ok(Err(e)) => if e.starts_with("sin decidir") { n.sin_decidir += 1 } else { n.rechazados += 1 },
            Ok(Ok(_)) => match comparar_con(&q, d, &g, c, verificar::Esfuerzo { casos: 4000, trabajo: 4_000_000, semilla: 77 }).dif {
                Some(x) => mal.push(format!("ESCAPA {que}: {x:.200}")),
                None => { n.equivalentes += 1; if std::env::var("LEV_LISTA").is_ok() { println!("  equivalente {que}: {:?} => {:?}", f.instrucciones.range(..=a).next_back().map(|x| x.1), g.instrucciones.range(..=a).next_back().map(|x| x.1)) } }
            },
        }
    }
    (n, mal)
}
#[test]
fn con_otro_original_no_se_demuestra() {
    let tope = std::env::var("LEV_MUTANTES").ok().and_then(|x| x.parse().ok()).unwrap_or(40);
    let mut rutas: Vec<(String, String)> = [Para::SysV, Para::Win64, Para::Arm64].into_iter().flat_map(|p| ["-O0", "-O2"].map(|o| (p, o))).filter_map(|(p, o)| Some((format!("{p:?} {o}"), compila(p, o)?))).collect();
    rutas.extend(std::env::var("LEV_PROGRAMAS").iter().flat_map(|x| x.split(':')).filter(|x| !x.is_empty()).map(|x| (x.rsplit('/').next().unwrap().to_string(), x.to_string())));
    let mut mal = vec![];
    for (nombre, ruta) in rutas {
        let (p, fs) = abre(&ruta);
        let r: Vec<_> = fs.par_iter().filter(|(_, f, c)| demostrar_funcion(&p, f, c, esfuerzo()).is_ok()).map(|(d, f, c)| estropea(&p, *d, f, c, tope)).collect();
        let s = |g: fn(&Cuenta) -> usize| r.iter().map(|x| g(&x.0)).sum::<usize>();
        println!("{nombre}: {} funciones; no se recupera {}, rechazados {} (con otra firma {}), sin decidir {}, equivalentes al ejecutar {}, mismas instrucciones {}, escapan {}", r.len(),
            s(|c| c.no_se_recupera), s(|c| c.rechazados), s(|c| c.otra_firma), s(|c| c.sin_decidir), s(|c| c.equivalentes), s(|c| c.mismas), r.iter().map(|x| x.1.len()).sum::<usize>());
        mal.extend(r.into_iter().flat_map(|x| x.1));
    }
    assert!(mal.is_empty(), "{}", mal.join("\n"));
}

/// `a + b` en cada arquitectura: solo se demuestra donde se sabe leer, y nunca con los bytes de otra.
#[test]
fn codigo_sin_formato() {
    let codigos: BTreeMap<&str, Vec<u8>> = [
        ("sysv", vec![0x8d, 0x04, 0x37, 0xc3]),
        ("win64", vec![0x8d, 0x04, 0x11, 0xc3]),
        ("x86", vec![0x8b, 0x44, 0x24, 0x04, 0x03, 0x44, 0x24, 0x08, 0xc3]),
        ("arm64", vec![0x20, 0, 0, 0x0b, 0xc0, 0x03, 0x5f, 0xd6]),
    ].into_iter().collect();
    let convenios: [(&str, &'static Convenio); 4] = [("sysv", &SYSV), ("win64", &WIN64), ("x86", &X86), ("arm64", &AAPCS64)];
    let prueba = |b: &[u8], conv: &'static Convenio, esf: Esfuerzo| -> Result<String, String> {
        let base = 0x40_0000;
        let q = Crudo { base, bytes: b.to_vec(), conv, firmas: Default::default() };
        estabilizar(&q, &[base], |d| format!("fun_{d:x}"), &q.firmas, &Default::default());
        let f = construir_seguro(&q, base)?;
        let c = generar(&f, &q)?;
        demostrar_funcion(&q, &f, &c, esf).map(|_| c.escribir())
    };
    let todo = Esfuerzo { alcance: Alcance::TODO, ..Default::default() };
    for (n, conv) in convenios {
        let r = prueba(&codigos[n], conv, Esfuerzo::default());
        assert_eq!(r.is_ok(), matches!(n, "sysv" | "win64"), "{n}: {r:?}");
        let r = prueba(&codigos[n], conv, todo);
        assert_eq!(r.is_ok(), n != "x86", "{n}: {r:?}");
        if n == "x86" { assert!(r.unwrap_err().contains("arquitectura")) } else { let t = r.unwrap(); assert!(t.contains("param_1 + param_2") || t.contains("param_2 + param_1"), "{t}") }
        // El C correcto de una arquitectura no vale para el mismo programa dicho de otra.
        for (m, otro) in convenios.iter().filter(|x| x.0 != n) {
            let q = Crudo { base: 0x40_0000, bytes: codigos[n].clone(), conv, firmas: Default::default() };
            let f = construir_seguro(&q, 0x40_0000).unwrap();
            let c = generar(&f, &q).unwrap();
            let q = Crudo { conv: otro, ..q };
            let r = demostrar_funcion(&q, &f, &c, todo);
            assert!(r.is_err() || (n, *m) == ("sysv", "sysv"), "el C de {n} se demuestra leyendo el código como {m}:\n{}", c.escribir());
        }
    }
}
