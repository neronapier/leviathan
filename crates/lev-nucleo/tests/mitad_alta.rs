//! Un `int` devuelto deja sin definir la mitad alta de RAX. Quien lo devuelve tal cual devuelve también 32 bits, y a
//! quien usa los 64 se le nota: las dos firmas se contradicen.
use iced_x86::code_asm::*;
use lev_nucleo::{convenio::*, func::*, generar::*, ir::masc, verificar::*};

const BASE: u64 = 0x40_0000;
const RANURA: u64 = 0x40_4000;
/// Función del programa que devuelve 32 bits, con la mitad alta definida o no.
const INTERNA: u64 = 0x40_1000;
struct Prog(Vec<u8>, bool);
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.0.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty()) }
    fn es_funcion(&self, d: u64) -> bool { d == BASE || d == INTERNA }
    fn firma(&self, d: u64) -> Option<Firma> {
        (d == INTERNA).then(|| Firma { nombre: "interna".into(), params: vec![], ret: Ret::Entero(32), variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: self.1 })
    }
    fn importada(&self, d: u64) -> Option<Firma> {
        (d == RANURA).then(|| Firma { nombre: "crea".into(), params: vec![(Lugar::Entero(0), 64)], ret: Ret::Entero(32), variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: true })
    }
    fn constante(&self, d: u64, w: u8) -> Option<u64> {
        let b = self.codigo(d)?.get(..w as usize / 8)?;
        Some(b.iter().rev().fold(0, |a, x| a << 8 | *x as u64) & masc(w))
    }
    fn convenio(&self) -> &'static Convenio { &SYSV }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> { self.codigo(d).map(|c| c[0]) }
    fn es_ranura(&self, d: u64) -> bool { d == RANURA }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String { format!("fun_{d:x}") }
    fn importada(&self, _: u64) -> String { "crea".into() }
}
fn monta(sucia: bool, cuerpo: impl Fn(&mut CodeAssembler)) -> (Func, Resultado, String) {
    let mut a = CodeAssembler::new(64).unwrap();
    cuerpo(&mut a);
    let p = Prog(a.assemble(BASE).unwrap(), sucia);
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 400);
    let t = c.escribir();
    assert!(r.dif.is_none(), "{:?}\n{t}", r.dif);
    assert!(r.validas >= 30, "solo {} entradas válidas\n{t}", r.validas);
    (f, r, t)
}
fn contradice(r: &Resultado) -> bool {
    r.dudas.iter().any(|d| d.contains("solo devuelve 32"))
}
/// `call [ranura]`, con la pila alineada.
fn llama(a: &mut CodeAssembler) {
    a.sub(rsp, 8).unwrap();
    a.call(qword_ptr(RANURA)).unwrap();
    a.add(rsp, 8).unwrap();
}

/// Como `dotlockLock` y `robust_close`: por un camino, lo que devolvió la llamada; por otro, una constante o una cuenta.
#[test]
fn devuelve_tal_cual_el_int_de_una_llamada() {
    let (f, r, t) = monta(false, |a| {
        let mut mal = a.create_label();
        llama(a);
        a.test(eax, eax).unwrap();
        a.js(mal).unwrap();
        a.ret().unwrap();
        a.set_label(&mut mal).unwrap();
        a.mov(eax, 0xf0a).unwrap();
        a.ret().unwrap();
    });
    assert_eq!(f.ret, Ret::Entero(32), "{t}");
    assert!(f.firma("f".into()).sucia);
    assert!(!contradice(&r), "{:?}", r.dudas);
}
/// Como `register`: el otro camino calcula en 64 bits. Quien llama no puede contar con los de arriba.
#[test]
fn llamada_final_y_un_valor_de_64() {
    let (f, _, t) = monta(false, |a| {
        let mut otro = a.create_label();
        a.test(rsi, rsi).unwrap();
        a.je(otro).unwrap();
        a.jmp(qword_ptr(RANURA)).unwrap();
        a.set_label(&mut otro).unwrap();
        a.lea(rax, qword_ptr(rdi + 1)).unwrap();
        a.ret().unwrap();
    });
    assert_eq!(f.ret, Ret::Entero(32), "{t}");
}
/// Como `Component::eq`: `sete al` conserva el resto de lo que dejó `bcmp`.
#[test]
fn un_byte_escrito_sobre_el_int_de_una_llamada() {
    let (f, r, t) = monta(false, |a| {
        llama(a);
        a.test(eax, eax).unwrap();
        a.sete(al).unwrap();
        a.ret().unwrap();
    });
    assert_eq!(f.ret, Ret::Entero(32), "{t}");
    assert!(!contradice(&r), "{:?}", r.dudas);
}
/// Usar los 64 bits no se tapa: queda dicho, y la función no puede pasar de N1.
#[test]
fn usar_la_mitad_alta_es_una_contradiccion() {
    let guarda = |interna: bool| move |a: &mut CodeAssembler| {
        a.push(rbx).unwrap();
        a.mov(rbx, rdi).unwrap();
        if interna { a.call(INTERNA).unwrap() } else { a.call(qword_ptr(RANURA)).unwrap() }
        a.mov(qword_ptr(rbx), rax).unwrap();
        a.pop(rbx).unwrap();
        a.ret().unwrap();
    };
    for (interna, sucia, mal) in [(false, false, true), (true, true, true), (true, false, false)] {
        let mut a = CodeAssembler::new(64).unwrap();
        guarda(interna)(&mut a);
        let p = Prog(a.assemble(BASE).unwrap(), sucia);
        let f = construir(&p, BASE).unwrap();
        assert_eq!(f.dudas.iter().any(|d| d.contains("solo devuelve 32")), mal, "interna {interna}, sucia {sucia}: {:?}", f.dudas);
        // El verificador, por su lado, lo ve sin ayuda de la duda.
        let r = comparar(&p, BASE, &f, &generar(&f, &p).unwrap(), 400);
        assert_eq!(r.dif.is_some(), mal, "interna {interna}, sucia {sucia}: {:?}", r.dif);
    }
}
/// Extender el resultado, con signo o sin él, lo define: vuelve a ser de 64.
#[test]
fn extendido_vale_entero() {
    for con_signo in [true, false] {
        let (f, r, t) = monta(false, |a| {
            llama(a);
            if con_signo { a.cdqe().unwrap() } else { a.mov(eax, eax).unwrap() }
            a.lea(rax, qword_ptr(rax * 8 + 5)).unwrap();
            a.ret().unwrap();
        });
        assert_eq!(f.ret, Ret::Entero(64), "{t}");
        assert!(!f.firma("f".into()).sucia && !contradice(&r), "{:?}\n{t}", r.dudas);
    }
}
/// `mov al, 1; ret`: lo que haya encima del byte es de quien llama, no parte del resultado.
#[test]
fn un_bool_se_devuelve_con_su_ancho() {
    let (f, r, t) = monta(false, |a| {
        a.cmp(dword_ptr(rdi), 5).unwrap();
        a.sete(al).unwrap();
        a.ret().unwrap();
    });
    assert_eq!(f.ret, Ret::Entero(8), "{t}");
    assert!(f.firma("f".into()).sucia && r.sin_valor.is_empty(), "{:?}\n{t}", r.sin_valor);
    // Con un `short` en un camino y un byte en otro, solo se puede contar con el byte.
    let (f, _, t) = monta(false, |a| {
        let mut otro = a.create_label();
        a.test(rsi, rsi).unwrap();
        a.je(otro).unwrap();
        a.mov(ax, word_ptr(rdi)).unwrap();
        a.ret().unwrap();
        a.set_label(&mut otro).unwrap();
        a.mov(al, byte_ptr(rdi + 8)).unwrap();
        a.ret().unwrap();
    });
    assert_eq!(f.ret, Ret::Entero(8), "{t}");
    // Con el registro entero puesto, no se recorta.
    let (f, _, t) = monta(false, |a| {
        a.xor(eax, eax).unwrap();
        a.cmp(dword_ptr(rdi), 5).unwrap();
        a.sete(al).unwrap();
        a.ret().unwrap();
    });
    assert_eq!(f.ret, Ret::Entero(32), "{t}");
}
