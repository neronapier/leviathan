//! Argumentos de las llamadas variádicas: cada uno se compara con el registro que le toca por su tipo.
use iced_x86::code_asm::*;
use lev_nucleo::{c::*, convenio::*, func::*, generar::*, ir::masc, verificar::*};

const BASE: u64 = 0x40_0000;
const RANURA: u64 = 0x40_4000;
struct Prog(Vec<u8>, &'static Convenio);
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> {
        self.0.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty())
    }
    fn es_funcion(&self, d: u64) -> bool {
        d == BASE
    }
    fn firma(&self, _: u64) -> Option<Firma> {
        None
    }
    /// `int escribe(const char *, ...)`
    fn importada(&self, d: u64) -> Option<Firma> {
        (d == RANURA).then(|| Firma { nombre: "escribe".into(), params: vec![(Lugar::Entero(0), 64)], ret: Ret::Entero(32), variadica: true, no_vuelve: false, modifica: None, limpia: 0, sucia: false })
    }
    fn constante(&self, d: u64, w: u8) -> Option<u64> {
        let b = self.codigo(d)?.get(..w as usize / 8)?;
        Some(b.iter().rev().fold(0, |a, x| a << 8 | *x as u64) & masc(w))
    }
    fn convenio(&self) -> &'static Convenio {
        self.1
    }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> {
        self.codigo(d).map(|c| c[0])
    }
    fn es_ranura(&self, d: u64) -> bool {
        d == RANURA
    }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String {
        format!("fun_{d:x}")
    }
    fn importada(&self, _: u64) -> String {
        "escribe".into()
    }
}
fn args(c: &mut FuncionC) -> &mut Vec<E> {
    c.cuerpo.iter_mut().find_map(|s| if let S::Llama { args, .. } = s { Some(args) } else { None }).expect("sin llamada")
}
/// `escribe(p, 3, 0, 0.0, p[0], p[1])` en System V, con AL = 3.
fn sysv() -> (Prog, Func, FuncionC) {
    let mut a = CodeAssembler::new(64).unwrap();
    a.sub(rsp, 8).unwrap();
    a.pxor(xmm0, xmm0).unwrap();
    a.movsd_2(xmm1, qword_ptr(rdi)).unwrap();
    a.movsd_2(xmm2, qword_ptr(rdi + 8)).unwrap();
    a.mov(esi, 3).unwrap();
    a.xor(edx, edx).unwrap();
    a.mov(eax, 3).unwrap();
    a.call(qword_ptr(RANURA)).unwrap();
    a.add(rsp, 8).unwrap();
    a.ret().unwrap();
    let p = Prog(a.assemble(BASE).unwrap(), &SYSV);
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    (p, f, c)
}
#[test]
fn un_double_cero_no_se_confunde_con_un_entero_cero() {
    let (p, f, mut c) = sysv();
    let t = c.escribir();
    assert_eq!(args(&mut c).iter().filter(|e| tipo(e) == Ty::F(64)).count(), 3, "{t}");
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none() && r.validas >= 30, "{r:?}\n{t}");
    // Sin el entero: 0.0 sigue siendo el primer vectorial aunque RDX valga cero.
    let v = args(&mut c);
    let k = v.iter().position(|e| tipo(e) == Ty::F(64)).unwrap();
    v.remove(k - 1);
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none() && r.validas >= 30, "{r:?}\n{}", c.escribir());
}
#[test]
fn un_double_pasado_como_entero_se_detecta() {
    let (p, f, c) = sysv();
    let n = args(&mut c.clone()).iter().filter(|e| tipo(e) == Ty::F(64)).count();
    assert_eq!(n, 3);
    for k in 0..n {
        let mut m = c.clone();
        let e = args(&mut m).iter_mut().filter(|e| tipo(e) == Ty::F(64)).nth(k).unwrap();
        // Los mismos bits con tipo entero: en C irían en el siguiente registro entero.
        *e = E::Bits(Ty::N(64), Box::new(e.clone()));
        let r = comparar(&p, BASE, &f, &m, 200);
        assert!(r.dif.is_some(), "{r:?}\n{}", m.escribir());
    }
}
#[test]
fn en_windows_la_posicion_es_comun() {
    // `escribe(p, 0.0, p[0])`: cada double va repetido en el registro entero de su posición.
    let mut a = CodeAssembler::new(64).unwrap();
    a.sub(rsp, 0x28).unwrap();
    a.xor(edx, edx).unwrap();
    a.mov(r8, qword_ptr(rcx)).unwrap();
    a.movq(xmm1, rdx).unwrap();
    a.movq(xmm2, r8).unwrap();
    a.call(qword_ptr(RANURA)).unwrap();
    a.add(rsp, 0x28).unwrap();
    a.ret().unwrap();
    let p = Prog(a.assemble(BASE).unwrap(), &WIN64);
    let f = construir(&p, BASE).unwrap();
    let mut c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none() && r.validas >= 30, "{r:?}\n{}", c.escribir());
    // Con tipo double también coincide; cambiados de posición, no.
    let v = args(&mut c);
    v.iter_mut().skip(1).for_each(|e| *e = E::Bits(Ty::F(64), Box::new(e.clone())));
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none() && r.validas >= 30, "{r:?}\n{}", c.escribir());
    args(&mut c).swap(1, 2);
    assert!(comparar(&p, BASE, &f, &c, 200).dif.is_some());
}
#[test]
fn un_unico_double_pasado_como_entero_se_detecta() {
    // `escribe(p, p[0])`: RSI no se toca, así que solo el tipo dice en qué registro va.
    let mut a = CodeAssembler::new(64).unwrap();
    a.sub(rsp, 8).unwrap();
    a.movsd_2(xmm0, qword_ptr(rdi)).unwrap();
    a.mov(eax, 1).unwrap();
    a.call(qword_ptr(RANURA)).unwrap();
    a.add(rsp, 8).unwrap();
    a.ret().unwrap();
    let p = Prog(a.assemble(BASE).unwrap(), &SYSV);
    let f = construir(&p, BASE).unwrap();
    let mut c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none() && r.validas >= 30, "{r:?}\n{}", c.escribir());
    let e = args(&mut c).last_mut().unwrap();
    assert_eq!(tipo(e), Ty::F(64));
    *e = E::Bits(Ty::N(64), Box::new(e.clone()));
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_some(), "{r:?}\n{}", c.escribir());
}
