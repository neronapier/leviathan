//! El verificador no puede dar por bueno un C que solo coincide mirando los bits del árbol: manda lo que haría un
//! compilador con el texto. Cada caso se aceptaba antes de que la máquina de C aplicase las conversiones.
use iced_x86::code_asm::*;
use lev_nucleo::{c::*, convenio::*, func::*, generar::*, ir::{B, U}, verificar::*};

const BASE: u64 = 0x40_0000;
const RANURA: u64 = 0x40_4000;
const INTERNA: u64 = 0x40_1000;
/// El código, los parámetros de la función importada y si es variádica.
struct Prog(Vec<u8>, Vec<(Lugar, u8)>, bool);
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.0.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty()) }
    fn es_funcion(&self, d: u64) -> bool { d == BASE || d == INTERNA }
    fn firma(&self, d: u64) -> Option<Firma> {
        (d == INTERNA).then(|| Firma { nombre: "interna".into(), params: vec![], ret: Ret::Entero(32), variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: false })
    }
    fn importada(&self, d: u64) -> Option<Firma> {
        (d == RANURA).then(|| Firma { nombre: "guarda".into(), params: self.1.clone(), ret: Ret::Entero(32), variadica: self.2, no_vuelve: false, modifica: None, limpia: 0, sucia: false })
    }
    fn constante(&self, _: u64, _: u8) -> Option<u64> { None }
    fn convenio(&self) -> &'static Convenio { &SYSV }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> { self.codigo(d).map(|c| c[0]) }
    fn es_ranura(&self, d: u64) -> bool { d == RANURA }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String { format!("fun_{d:x}") }
    fn importada(&self, _: u64) -> String { "guarda".into() }
}
fn monta(params: Vec<(Lugar, u8)>, f: impl FnOnce(&mut CodeAssembler)) -> (Prog, Func, FuncionC) {
    let mut a = CodeAssembler::new(64).unwrap();
    f(&mut a);
    let p = Prog(a.assemble(BASE).unwrap(), params, false);
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    (p, f, c)
}
fn n2(p: &Prog, f: &Func, c: &FuncionC) -> bool {
    let r = comparar(p, BASE, f, c, 200);
    r.dif.is_none() && limitaciones(&r, 30, 1.0).is_empty()
}
fn x(c: &FuncionC) -> E { E::Var(c.params[0].0.clone(), c.params[0].1) }
fn bx(e: E) -> Box<E> { Box::new(e) }

#[test]
fn un_double_pasado_a_un_parametro_entero_no_es_n2() {
    let (p, f, c) = monta(vec![(Lugar::Entero(0), 64)], |a| {
        a.sub(rsp, 8).unwrap();
        a.movq(rdi, xmm0).unwrap();
        a.call(qword_ptr(RANURA)).unwrap();
        a.add(rsp, 8).unwrap();
        a.ret().unwrap();
    });
    assert!(n2(&p, &f, &c), "{}", c.escribir());
    let mut m = c.clone();
    let S::Llama { args, .. } = m.cuerpo.iter_mut().find(|s| matches!(s, S::Llama { .. })).unwrap() else { unreachable!() };
    assert_eq!(c.params[0].1, Ty::F(64));
    // `guarda(param_1)` en vez de `guarda(double_bits(param_1))`: C pasa el número, no sus bits.
    args[0] = x(&c);
    assert!(!n2(&p, &f, &m), "{}", m.escribir());
}
#[test]
fn double_bits_no_tiene_signo() {
    // movq rax, xmm0; shr rax, 63; ret: el signo.
    let (p, f, c) = monta(vec![], |a| { a.movq(rax, xmm0).unwrap(); a.shr(rax, 63).unwrap(); a.ret().unwrap(); });
    assert!(n2(&p, &f, &c), "{}", c.escribir());
    let mut m = c.clone();
    // `double_bits(x) < 0` es siempre falso aunque el árbol diga que compara con signo.
    let i = Ty::I(64);
    let con = |e: E| vec![S::Retorna(Some(E::Bin(B::Slt, i, bx(e), bx(E::Num(0, i)))))];
    m.cuerpo = con(E::Bits(i, bx(x(&c))));
    assert!(!n2(&p, &f, &m), "{}", m.escribir());
    m.cuerpo = con(E::Cast(i, bx(E::Bits(Ty::N(64), bx(x(&c))))));
    assert!(n2(&p, &f, &m), "{}", m.escribir());
}
#[test]
fn manda_la_declaracion_de_la_variable() {
    // movsxd rax, edi; ret
    let (p, f, c) = monta(vec![], |a| { a.movsxd(rax, edi).unwrap(); a.ret().unwrap(); });
    assert!(n2(&p, &f, &c), "{}", c.escribir());
    for (declara, vale) in [(Ty::I(32), true), (Ty::N(32), false)] {
        let mut m = c.clone();
        m.ret = Some(Ty::I(64));
        m.vars = vec![("v".into(), declara)];
        m.cuerpo = vec![S::Asigna("v".into(), Ty::I(32), x(&c), 0), S::Retorna(Some(E::Var("v".into(), Ty::I(32))))];
        assert_eq!(n2(&p, &f, &m), vale, "{}", m.escribir());
    }
}
#[test]
fn el_tipo_de_una_ayuda_es_el_del_preludio() {
    // popcnt eax, edi; not eax; movsxd rax, eax; ret: `~popcount32(x)` es unsigned, y al ensanchar no se extiende el signo.
    let (p, f, c) = monta(vec![], |a| { a.popcnt(eax, edi).unwrap(); a.not(eax).unwrap(); a.movsxd(rax, eax).unwrap(); a.ret().unwrap(); });
    assert!(n2(&p, &f, &c), "{}", c.escribir());
    let mut m = c.clone();
    let i = Ty::I(32);
    m.cuerpo = vec![S::Retorna(Some(E::Un(U::Not, i, bx(E::Un(U::Popcnt, i, bx(x(&c)))))))];
    m.ret = Some(Ty::I(64));
    assert!(!n2(&p, &f, &m), "{}", m.escribir());
}
#[test]
fn las_etiquetas_de_un_natural_estrecho_no_llevan_signo() {
    let e = E::Mem(Ty::N(8), bx(E::Var("p".into(), Ty::N(64))));
    let c = FuncionC { nombre: "f".into(), varios: None, ret: None, par: false, par_doble: false, base_hilo: None, ptr32: false, largo: false, variadica: false, params: vec![("p".into(), Ty::N(64))], vars: vec![], marco: None, registros: vec![], punteros: vec![], cuerpo: vec![S::Conmuta(e, vec![(vec![158], vec![S::Rompe])], vec![])] };
    assert!(c.escribir().contains("case 158:"), "{}", c.escribir());
}
#[test]
fn lo_que_c_no_define_no_equivale_a_detenerse() {
    // ud2 frente a una división entre cero.
    let (p, f, c) = monta(vec![], |a| a.ud2().unwrap());
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none(), "{r:?}\n{}", c.escribir());
    let mut m = c.clone();
    m.vars = vec![("v".into(), Ty::I(32))];
    let i = Ty::I(32);
    m.cuerpo = vec![S::Asigna("v".into(), i, E::Div { resto: false, t: i, a: bx(E::Num(1, i)), b: bx(E::Num(0, i)) }, 0), S::Trampa];
    assert!(comparar(&p, BASE, &f, &m, 200).dif.is_some(), "{}", m.escribir());
}
#[test]
fn sumar_un_bit_es_cambiarlo() {
    let v = || bx(E::Var("v".into(), Ty::Bool));
    let c = FuncionC { nombre: "f".into(), varios: None, ret: Some(Ty::Bool), par: false, par_doble: false, base_hilo: None, ptr32: false, largo: false, variadica: false, params: vec![("v".into(), Ty::Bool)], vars: vec![], marco: None, registros: vec![], punteros: vec![], cuerpo: vec![S::Retorna(Some(E::Bin(B::Add, Ty::Bool, v(), bx(E::Num(1, Ty::Bool)))))] };
    assert!(c.escribir().contains("v != true"), "{}", c.escribir());
}
/// Si se recoge un `double` de una función que declara un entero, la llamada se escribe con una conversión de la función
/// que borra su prototipo: un `int` ya no se ensancha al pasarlo a un parámetro de 64 bits.
#[test]
fn sin_prototipo_nada_ensancha_los_argumentos() {
    let (p, f, c) = monta(vec![(Lugar::Entero(0), 64)], |a| {
        a.sub(rsp, 24).unwrap();
        a.movsxd(rdi, edi).unwrap();
        a.call(qword_ptr(RANURA)).unwrap();
        a.addsd(xmm0, xmm0).unwrap();
        a.add(rsp, 24).unwrap();
        a.ret().unwrap();
    });
    assert!(c.escribir().contains("((double (*)())guarda)("), "{}", c.escribir());
    // Contradice la firma y eso ya lo deja en N1; aquí importa que la comparación vea el argumento.
    let igual = |c: &FuncionC| comparar(&p, BASE, &f, c, 200).dif.is_none();
    assert!(igual(&c), "{}", c.escribir());
    let mut m = c.clone();
    let S::Llama { args, .. } = m.cuerpo.iter_mut().find(|s| matches!(s, S::Llama { .. })).unwrap() else { unreachable!() };
    assert_eq!(c.params[0].1.bits(), 32);
    args[0] = E::Cast(Ty::I(32), bx(x(&c)));
    assert!(!igual(&m), "{}", m.escribir());
}
/// Dos `double` devueltos en XMM0 y XMM1.
#[test]
fn un_par_de_double_se_compara_por_sus_dos_mitades() {
    let (p, f, mut c) = monta(vec![], |a| { a.addsd(xmm0, xmm1).unwrap(); a.mulsd(xmm1, xmm1).unwrap(); a.ret().unwrap(); });
    let mut f = f;
    f.ret = Ret::ParFlot;
    (c.ret, c.par_doble) = (None, true);
    let d = Ty::F(64);
    let v = |k: usize| bx(E::Var(format!("p{k}"), d));
    c.params = vec![("p0".into(), d), ("p1".into(), d)];
    let suma = E::Bin(B::FAdd, d, v(0), v(1));
    c.cuerpo = vec![S::RetornaPar(suma.clone(), E::Bin(B::FMul, d, v(1), v(1)))];
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none() && lev_nucleo::c::incoherencias(&c).is_empty(), "{r:?} {}", c.escribir());
    c.cuerpo = vec![S::RetornaPar(suma, *v(1))];
    assert!(comparar(&p, BASE, &f, &c, 200).dif.is_some(), "{}", c.escribir());
}
/// El signo de un `double` mirado como entero: la ayuda da un natural, así que la comparación necesita la conversión.
#[test]
fn el_signo_de_los_bits_de_un_double() {
    let (p, f, c) = monta(vec![], |a| {
        a.movq(rcx, xmm0).unwrap();
        a.mov(eax, 7).unwrap();
        a.mov(edx, 9).unwrap();
        a.test(rcx, rcx).unwrap();
        a.cmovs(eax, edx).unwrap();
        a.ret().unwrap();
    });
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none(), "{:?}\n{}", r.dif, c.escribir());
}
/// Una función variádica se declara sin parámetros: un 5 llegaría como `int` a un parámetro de 64 bits.
#[test]
fn una_constante_para_una_variadica_se_ensancha() {
    let mut p = Prog(vec![], vec![(Lugar::Entero(0), 64)], true);
    let mut a = CodeAssembler::new(64).unwrap();
    a.sub(rsp, 8).unwrap();
    a.mov(edi, 5).unwrap();
    a.xor(eax, eax).unwrap();
    a.call(qword_ptr(RANURA)).unwrap();
    a.add(rsp, 8).unwrap();
    a.ret().unwrap();
    p.0 = a.assemble(BASE).unwrap();
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    assert!(c.escribir().contains("guarda((uint64_t)5"), "{}", c.escribir());
    assert!(comparar(&p, BASE, &f, &c, 200).dif.is_none(), "{}", c.escribir());
}
/// `int` guardado en 64 bits: el original deja ceros encima y C extendería el signo.
#[test]
fn un_int_devuelto_y_guardado_en_64_bits() {
    let (p, f, c) = monta(vec![], |a| {
        a.push(rbx).unwrap();
        a.mov(rbx, rdi).unwrap();
        a.call(INTERNA).unwrap();
        a.mov(qword_ptr(rbx), rax).unwrap();
        a.pop(rbx).unwrap();
        a.ret().unwrap();
    });
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none(), "{:?}\n{}", r.dif, c.escribir());
}
/// El original mira un bit de lo que devuelve la llamada; `_Bool r = f()` guardaría si es distinto de cero.
#[test]
fn un_bit_del_resultado_no_es_si_es_distinto_de_cero() {
    let (p, f, c) = monta(vec![], |a| {
        let mut no = a.create_label();
        a.sub(rsp, 8).unwrap();
        a.call(INTERNA).unwrap();
        a.add(rsp, 8).unwrap();
        a.bt(eax, 0).unwrap();
        a.jnc(no).unwrap();
        a.mov(eax, 7).unwrap();
        a.ret().unwrap();
        a.set_label(&mut no).unwrap();
        a.mov(eax, 9).unwrap();
        a.ret().unwrap();
    });
    assert!(n2(&p, &f, &c), "{:?}\n{}", comparar(&p, BASE, &f, &c, 400).dif, c.escribir());
}
/// `(c ? 65 : 67) << 56` desplaza un `int`, y eso no está definido: hay que poner delante el tipo de 64 bits.
#[test]
fn se_desplaza_lo_elegido_entre_dos_constantes_con_su_ancho() {
    let (p, f, c) = monta(vec![], |a| {
        a.mov(eax, 65).unwrap();
        a.mov(ecx, 67).unwrap();
        a.cmp(rdi, 66).unwrap();
        a.cmovg(rax, rcx).unwrap();
        a.shl(rax, 56).unwrap();
        a.ret().unwrap();
    });
    assert!(n2(&p, &f, &c), "{:?}\n{}", comparar(&p, BASE, &f, &c, 400).dif, c.escribir());
}
