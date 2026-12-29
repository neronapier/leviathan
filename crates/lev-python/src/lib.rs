//! Decompilador de archivos `.pyc` de CPython 3.8 a 3.14.
//!
//! Fases: marshal → instrucciones comunes a todas las versiones → grafo de flujo → reducción de
//! expresiones → estructuración → texto. Lo que no se puede reconstruir se entrega como
//! desensamblado comentado dentro de su función y se anota.
#![forbid(unsafe_code)]

mod ast;
mod desens;
mod estructura;
mod exec;
mod grafo;
mod imprimir;
mod instr;
mod marshal;
mod patron;
mod relaciones;
mod tablas;
mod verifica;

use ast::St;
use exec::{Modo, R, V};
use imprimir::{Cuerpo, Impresor, Usos};
use instr::Op;
use lev_comun::{Archivo, Hilos, Salida};
use marshal::{Codigo, Modulo};
use rayon::prelude::*;

/// Pila de los hilos de trabajo: el árbol sintáctico se recorre con recursión acotada.
const PILA: usize = 256 << 20;
static HILOS: Hilos = Hilos::con_pila(PILA);

/// Recuento de códigos (funciones, clases, módulo) recuperados y fallidos.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Recuento {
    pub recuperados: usize,
    pub fallidos: usize,
}

pub fn decompilar(bytes: &[u8]) -> Result<Salida, String> {
    decompilar_con_recuento(bytes).map(|x| x.0)
}

pub fn decompilar_con_recuento(bytes: &[u8]) -> Result<(Salida, Recuento), String> {
    HILOS.ejecutar(|| interno(bytes))?
}

fn interno(bytes: &[u8]) -> Result<(Salida, Recuento), String> {
    let m = marshal::leer(bytes)?;
    let cuerpos: Vec<Cuerpo> = (0..m.codigos.len()).into_par_iter().map(|k| analiza_codigo(&m, k)).collect();
    let raiz = &m.codigos[m.raiz];
    let nombre = raiz.archivo.rsplit(['/', '\\']).next().unwrap_or("");
    let base: String = nombre.strip_suffix(".py").unwrap_or(nombre).chars().map(|c| if c.is_alphanumeric() || "-_.".contains(c) { c } else { '_' }).collect();
    let base = base.trim_matches('.');
    let ruta = format!("{}.py", if base.is_empty() { "modulo" } else { base });
    let (cuerpo, notas, rec, fal) = Impresor::nuevo(&m, &cuerpos).modulo();
    let texto = format!("# Recuperado del bytecode de CPython 3.{}\n{cuerpo}", m.ver);
    let grafo = relaciones::grafo(&m, &cuerpos, &ruta, &texto);
    Ok((Salida { lenguaje: "Python", archivos: vec![Archivo { ruta, texto }], notas, grafo }, Recuento { recuperados: rec, fallidos: fal }))
}

fn analiza_codigo(m: &Modulo, k: usize) -> Cuerpo {
    let c = &m.codigos[k];
    match instr::descodifica(m.ver, c) {
        Ok(p) => {
            let usos = Usos::de(&p.ins, c);
            Cuerpo { sts: sentencias(m, k, p), usos }
        }
        Err(e) => Cuerpo { sts: Err(e), usos: Usos::default() },
    }
}

fn sentencias(m: &Modulo, k: usize, p: instr::Prog) -> R<Vec<St>> {
    let mut g = preparar(m, k, p)?;
    estructura::incrustadas(&mut g)?;
    estructura::estructura(&mut g, Vec::<V>::new(), m.codigos[k].flags & 2 == 0)
}

/// Grafo de un código con las expresiones ya reducidas.
fn preparar(m: &Modulo, k: usize, mut p: instr::Prog) -> R<grafo::Grafo<'_>> {
    let c: &Codigo = &m.codigos[k];
    let es_func = c.flags & 2 != 0;
    let anot = c.nombre.starts_with("__annotate");
    if anot && p.ins.iter().any(|i| i.op == Op::GuardaSub) && p.ins.iter().any(|i| matches!(&i.op, Op::Valor(x) if matches!(&**x, ast::Expr::Interno("NotImplementedError", _)))) {
        // __annotate__ de módulo o clase: rellena un diccionario que nunca sale de la pila.
        let n = p.ins.len();
        for i in 0..n {
            match p.ins[i].op {
                Op::Mapa(0) => p.ins[i].op = Op::Nop,
                Op::Dup(2) => p.ins[i].op = Op::Nop,
                Op::GuardaSub => p.ins[i].op = Op::Anota,
                Op::Ret => p.ins[i].op = Op::Reraise,
                _ => {}
            }
        }
    }
    let mut g = grafo::Grafo::construye(&m.codigos, m.ver, p)?;
    g.modo = if anot {
        Modo::Anotaciones
    } else if matches!(&*c.nombre, "<listcomp>" | "<setcomp>" | "<dictcomp>") {
        Modo::Comprension
    } else {
        Modo::Normal
    };
    g.clasifica()?;
    g.quita_finally()?;
    g.une_copias(!es_func);
    g.quita_atajos();
    g.normaliza_conserva();
    g.separa_mientras();
    g.reduce();
    if g.une_mientras() {
        g.reduce();
    }
    Ok(g)
}

/// Vuelca el grafo reducido de los códigos llamados `nombre` (ayuda para depurar el motor).
#[doc(hidden)]
pub fn volcar_grafo(bytes: &[u8], nombre: &str) -> Result<String, String> {
    let m = marshal::leer(bytes)?;
    let mut s = String::new();
    for (k, c) in m.codigos.iter().enumerate().filter(|(_, c)| &*c.nombre == nombre) {
        let r = instr::descodifica(m.ver, c).and_then(|p| preparar(&m, k, p));
        match r {
            Ok(g) => {
                s += &format!("== {} entrada {}\n", c.cualificado, g.entrada);
                for b in g.vivos() {
                    let x = &g.b[b];
                    s += &format!("[{b}] ctx {} ord {}{}\n", x.ctx, x.ord, if x.mientras { " while" } else { "" });
                    x.ins.iter().for_each(|i| s += &format!("     {:>4} {:?}\n", i.linea(), i.op));
                    s += &format!("   → {:?}\n", x.t);
                }
                for (i, r) in g.reg.iter().enumerate() {
                    s += &format!("región {i}: {r:?}\n");
                }
            }
            Err(e) => s += &format!("== {}: {e}\n", c.cualificado),
        }
    }
    Ok(s)
}
