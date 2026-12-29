//! En 32 bits, el primer argumento de la pila sigue a la dirección de retorno. Si el verificador los mira juntos, no puede
//! saber de dónde sale ese argumento y no propone los valores que distinguen un C equivocado.
#[path = "comun/muta.rs"]
#[allow(dead_code)]
mod muta;
use iced_x86::code_asm::*;
use lev_nucleo::{convenio::*, func::*, generar::*, verificar::*};
use muta::mutante;

const BASE: u64 = 0x40_0000;
struct Prog(Vec<u8>);
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.0.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty()) }
    fn es_funcion(&self, d: u64) -> bool { d == BASE }
    fn firma(&self, _: u64) -> Option<Firma> { None }
    fn importada(&self, _: u64) -> Option<Firma> { None }
    fn constante(&self, _: u64, _: u8) -> Option<u64> { None }
    fn convenio(&self) -> &'static Convenio { &X86 }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> { self.codigo(d).map(|c| c[0]) }
    fn es_ranura(&self, _: u64) -> bool { false }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String { format!("fun_{d:x}") }
    fn importada(&self, _: u64) -> String { unreachable!() }
}
/// `int finitef(float x)`, como la compila GCC: ningún C con otra constante puede llegar a N2.
#[test]
fn se_distingue_la_constante_con_que_se_compara() {
    let mut a = CodeAssembler::new(32).unwrap();
    a.xor(eax, eax).unwrap();
    a.mov(edx, dword_ptr(esp + 4)).unwrap();
    a.and(edx, 0x7fff_ffff).unwrap();
    a.cmp(edx, 0x7f80_0000).unwrap();
    a.setb(al).unwrap();
    a.ret().unwrap();
    let p = Prog(a.assemble(BASE).unwrap());
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none(), "{:?}\n{}", r.dif, c.escribir());
    let (mut hay, mut escapan) = (0, vec![]);
    for k in 0.. {
        let Some((g, que)) = mutante(&c, k) else { break };
        if !que.starts_with("0x7f800000 => ") { continue }
        hay += 1;
        let r = comparar(&p, BASE, &f, &g, 200);
        if r.dif.is_none() && limitaciones(&r, 30, 1.0).is_empty() { escapan.push(que) }
    }
    assert!(hay > 1 && escapan.is_empty(), "{hay} {escapan:?}\n{}", c.escribir());
}
