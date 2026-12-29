//! C convierte según los tipos que declara el texto, no según los que lleva anotados el árbol. N3 tiene que hacer lo mismo.
mod crudo;
use crudo::*;
use lev_logica::funciones::{Alcance, Esfuerzo, demostrar_funcion};
use lev_nucleo::{c::{Dest, E, FuncionC, S, Ty}, convenio::*, func::*, generar::*, ir::{B, U}, programa::*};

const BASE: u64 = 0x40_0000;
fn monta(bytes: &[u8]) -> (Crudo, Func, FuncionC) {
    let q = Crudo { base: BASE, bytes: bytes.to_vec(), conv: &SYSV, firmas: Default::default() };
    estabilizar(&q, &[BASE], |d| format!("fun_{d:x}"), &q.firmas, &Default::default());
    let f = construir_seguro(&q, BASE).unwrap();
    let c = generar(&f, &q).unwrap();
    (q, f, c)
}
fn todo() -> Esfuerzo { Esfuerzo { alcance: Alcance::TODO, ..Default::default() } }

#[test]
fn devolver_un_double_como_entero_convierte() {
    // movq rax, xmm0; ret: los bits del double, no su valor.
    let (q, f, c) = monta(&[0x66, 0x48, 0x0f, 0x7e, 0xc0, 0xc3]);
    assert!(demostrar_funcion(&q, &f, &c, todo()).is_ok(), "{}", c.escribir());
    let mut m = c.clone();
    let p = m.params[0].clone();
    assert_eq!(p.1, Ty::F(64), "{}", c.escribir());
    m.cuerpo = vec![S::Retorna(Some(E::Var(p.0.clone(), p.1)))];
    assert!(demostrar_funcion(&q, &f, &m, todo()).is_err(), "{}", m.escribir());
    // La anotación miente: el texto es el mismo y tiene que dar lo mismo.
    m.cuerpo = vec![S::Retorna(Some(E::Var(p.0.clone(), Ty::N(64))))];
    assert!(demostrar_funcion(&q, &f, &m, todo()).is_err(), "{}", m.escribir());
}
#[test]
fn manda_la_declaracion_de_la_variable() {
    // movsxd rax, edi; ret. Con la variable declarada sin signo, C extiende con ceros aunque la asignación diga int32_t.
    let (q, f, c) = monta(&[0x48, 0x63, 0xc7, 0xc3]);
    assert!(demostrar_funcion(&q, &f, &c, todo()).is_ok(), "{}", c.escribir());
    let p = c.params[0].clone();
    for (declara, vale) in [(Ty::I(32), true), (Ty::N(32), false)] {
        let mut m = c.clone();
        m.ret = Some(Ty::I(64));
        m.vars = vec![("v".into(), declara)];
        m.cuerpo = vec![S::Asigna("v".into(), Ty::I(32), E::Var(p.0.clone(), p.1), BASE), S::Retorna(Some(E::Var("v".into(), Ty::I(32))))];
        let r = demostrar_funcion(&q, &f, &m, todo());
        assert_eq!(r.is_ok(), vale, "{r:?}\n{}", m.escribir());
    }
}
#[test]
fn las_ayudas_del_preludio_tienen_su_tipo() {
    // popcnt eax, edi; not; movsxd: `popcount32` es sin signo aunque el árbol diga lo contrario.
    let (q, f, c) = monta(&[0xf3, 0x0f, 0xb8, 0xc7, 0xf7, 0xd0, 0x48, 0x63, 0xc0, 0xc3]);
    assert!(demostrar_funcion(&q, &f, &c, todo()).is_ok(), "{}", c.escribir());
    let mut m = c.clone();
    let p = c.params[0].clone();
    m.ret = Some(Ty::I(64));
    let cuenta = E::Un(U::Popcnt, Ty::I(32), Box::new(E::Var(p.0, p.1)));
    m.cuerpo = vec![S::Retorna(Some(E::Bin(B::Xor, Ty::I(32), Box::new(cuenta), Box::new(E::Num(0xffff_ffff, Ty::I(32))))))];
    m.vars.clear();
    assert!(demostrar_funcion(&q, &f, &m, todo()).is_err(), "{}", m.escribir());
}
#[test]
fn pasar_un_double_a_un_entero_convierte() {
    // call +0 … `g(double_bits(x))`: pasar `x` a un parámetro entero convierte el valor.
    // sub rsp,8; movq rdi,xmm0; call g; add rsp,8; ret   g: mov rax,rdi; ret
    let bytes = [0x48, 0x83, 0xec, 0x08, 0x66, 0x48, 0x0f, 0x7e, 0xc7, 0xe8, 5, 0, 0, 0, 0x48, 0x83, 0xc4, 0x08, 0xc3, 0x48, 0x89, 0xf8, 0xc3];
    let q = Dos(Crudo { base: BASE, bytes: bytes.to_vec(), conv: &SYSV, firmas: Default::default() }, BASE + 19);
    estabilizar(&q, &[BASE, q.1], |d| format!("fun_{d:x}"), &q.0.firmas, &Default::default());
    let f = construir_seguro(&q, BASE).unwrap();
    let c = generar(&f, &q).unwrap();
    let x = c.params[0].clone();
    assert_eq!(x.1, Ty::F(64), "{}", c.escribir());
    let x = E::Var(x.0, x.1);
    for (arg, vale) in [(E::Bits(Ty::N(64), Box::new(x.clone())), true), (x, false)] {
        let mut m = c.clone();
        let mut n = 0;
        for s in &mut m.cuerpo {
            if let S::Llama { a: Dest::Func(..), args, .. } = s {
                args[0] = arg.clone();
                n += 1;
            }
        }
        assert_eq!(n, 1, "{}", c.escribir());
        let r = demostrar_funcion(&q, &f, &m, todo());
        assert_eq!(r.is_ok(), vale, "{r:?}\n{}", m.escribir());
    }
}
/// `case -98:` y `case 158:` no son lo mismo con un `uint8_t`.
#[test]
fn las_etiquetas_llevan_el_signo_del_switch() {
    // cmp dil,0x9e; sete al; movzx eax,al; ret
    let (q, f, c) = monta(&[0x40, 0x80, 0xff, 0x9e, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]);
    let p = c.params[0].clone();
    let t = c.ret.unwrap();
    for w in [Ty::N(8), Ty::I(8)] {
        let mut m = c.clone();
        let a = E::Cast(w, Box::new(E::Var(p.0.clone(), p.1)));
        m.cuerpo = vec![S::Conmuta(a, vec![(vec![0x9e], vec![S::Retorna(Some(E::Num(1, t)))])], vec![S::Retorna(Some(E::Num(0, t)))])];
        m.vars.clear();
        let r = demostrar_funcion(&q, &f, &m, todo());
        assert!(r.is_ok(), "{r:?}\n{}", m.escribir());
    }
}
