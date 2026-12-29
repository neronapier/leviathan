//! La reescritura con tipos conserva el significado y se escribe como se espera.
use lev_nucleo::c::{Dest, FuncionC, E, S, Ty};
use lev_nucleo::func::Ret;
use lev_nucleo::ir::{B, U};
use lev_nucleo::tipar::{tipar, Campo, Estructura, Tipos};

const N64: Ty = Ty::N(64);
const I32: Ty = Ty::I(32);
fn b(e: E) -> Box<E> { Box::new(e) }
fn v(n: &str, t: Ty) -> E { E::Var(n.into(), t) }
fn mas(a: E, k: u64) -> E { E::Bin(B::Add, N64, b(a), b(E::Num(k, N64))) }
fn suma(n: &str, k: u64) -> S { S::Asigna(n.into(), I32, E::Bin(B::Add, I32, b(v(n, I32)), b(E::Num(k, I32))), 0) }
fn menor(n: &str, k: u64) -> E { E::Bin(B::Slt, I32, b(v(n, I32)), b(E::Num(k, I32))) }
fn llama(e: E) -> S { S::Llama { r: None, r2: None, mas: vec![], a: Dest::Func(0x20, "usa".into()), args: vec![e], dir: 0, ret: Ret::Nada } }
fn funcion(params: Vec<(String, Ty)>, vars: Vec<(String, Ty)>, cuerpo: Vec<S>) -> FuncionC {
    FuncionC { nombre: "f".into(), ret: None, par: false, par_doble: false, varios: None, base_hilo: None, ptr32: false, largo: false, variadica: false, params, vars, marco: None, registros: vec![], punteros: vec![], cuerpo }
}
fn lista() -> Tipos {
    let c = |desp, n: &str, t, apunta| Campo { desp, nombre: n.into(), t, apunta };
    let mut t = Tipos { estructuras: vec![Estructura { nombre: "struct nodo".into(), campos: vec![c(0, "valor", Some(I32), None), c(8, "sig", None, Some(0))] }], ..Default::default() };
    t.params.insert((0x10, 0), 0);
    t
}

#[test]
fn campos_encadenados() {
    // while (p != 0) { usa(*(int *)p); p = *(uint64_t *)(p + 8); }
    let p = || v("p", N64);
    let c = E::Un(U::Not, Ty::Bool, b(E::Bin(B::Eq, N64, b(p()), b(E::Num(0, N64)))));
    let f = funcion(vec![("p".into(), N64)], vec![], vec![S::Mientras(c, vec![llama(E::Mem(I32, b(p()))), S::Asigna("p".into(), N64, E::Mem(N64, b(mas(p(), 8))), 0)])]);
    let t = tipar(&f, 0x10, &lista(), true).unwrap().escribir();
    for x in ["struct nodo *p", "while (p != 0)", "usa(p->valor)", "p = p->sig;"] { assert!(t.contains(x), "falta {x}:\n{t}") }
}
#[test]
fn un_desplazamiento_sin_campo_se_queda() {
    let f = funcion(vec![("p".into(), N64)], vec![], vec![llama(E::Mem(I32, b(mas(v("p", N64), 4))))]);
    let t = tipar(&f, 0x10, &lista(), true).map_or_else(|| f.escribir(), |x| x.escribir());
    assert!(!t.contains("->"), "{t}");
}
#[test]
fn bucles_para() {
    let ini = |k| S::Asigna("i".into(), I32, E::Num(k, I32), 0);
    let cuerpo = || vec![llama(v("i", I32)), suma("i", 1)];
    let para = |v: Vec<S>| tipar(&funcion(vec![], vec![("i".into(), I32)], v), 0, &Tipos::default(), true).map(|f| f.escribir());
    let t = para(vec![ini(0), S::Mientras(menor("i", 9), cuerpo())]).unwrap();
    assert!(t.contains("for (i = 0; i < 9; i++)") || t.contains("for (i = 0; i <= 8; i++)"), "{t}");
    assert!(para(vec![ini(0), S::Hasta(cuerpo(), menor("i", 9))]).unwrap().contains("for (i = 0; "));
    // Con 20 el cuerpo se ejecuta una vez y `for` no entraría.
    assert!(para(vec![ini(20), S::Hasta(cuerpo(), menor("i", 9))]).is_none());
    // `continue` se saltaría el paso en el original y no en el `for`.
    let sigue = vec![S::Si(menor("i", 3), vec![S::Continua], vec![]), llama(v("i", I32)), suma("i", 1)];
    assert!(para(vec![ini(0), S::Mientras(menor("i", 9), sigue)]).is_none());
    // El salto al paso sí es un `continue`.
    let salta = vec![S::Si(menor("i", 3), vec![S::Ve(7)], vec![]), llama(v("i", I32)), S::Etiqueta(7), suma("i", 1)];
    let t = para(vec![ini(0), S::Mientras(menor("i", 9), salta)]).unwrap();
    assert!(t.contains("continue;") && !t.contains("goto"), "{t}");
    let sin = vec![S::Si(menor("i", 3), vec![S::Rompe], vec![]), suma("i", 1)];
    assert!(para(vec![ini(9), S::Bucle(sin)]).unwrap().contains("for (i = 9;; i++)"));
}
