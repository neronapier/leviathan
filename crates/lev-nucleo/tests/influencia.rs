//! Para N2 no basta con pasar por una decisión en los dos sentidos: alguna entrada tiene que dejar ver que importa. Si no,
//! un C que decida al revés pasaría por bueno.
use iced_x86::code_asm::*;
use lev_nucleo::{c::*, convenio::*, func::*, generar::*, verificar::*};

const BASE: u64 = 0x40_0000;
const RANURA: u64 = 0x40_4000;
/// El código y la firma de la función importada.
struct Prog(Vec<u8>, Vec<(Lugar, u8)>);
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.0.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty()) }
    fn es_funcion(&self, d: u64) -> bool { d == BASE }
    fn firma(&self, _: u64) -> Option<Firma> { None }
    fn importada(&self, d: u64) -> Option<Firma> {
        (d == RANURA).then(|| Firma { nombre: "guarda".into(), params: self.1.clone(), ret: Ret::Entero(32), variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: false })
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
    let p = Prog(a.assemble(BASE).unwrap(), params);
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    (p, f, c)
}
fn faltas(p: &Prog, f: &Func, c: &FuncionC) -> Vec<String> {
    let r = comparar(p, BASE, f, c, 200);
    assert!(r.dif.is_none(), "{:?}\n{}", r.dif, c.escribir());
    limitaciones(&r, 30, 1.0)
}
/// Falta exactamente eso, y se dice en qué instrucción.
fn falta(v: &[String], que: &str, dir: u64) {
    assert!(v.len() == 1 && v[0].contains(que) && v[0].contains(&format!("0x{dir:x}")), "{v:?}");
}

/// `if (x == 7) {} return y;`: se ven las dos salidas y ninguna cambia nada.
#[test]
fn una_decision_que_no_se_nota_no_es_n2() {
    let (p, f, c) = monta(vec![], |a| {
        let mut l = a.create_label();
        a.mov(eax, esi).unwrap();
        a.cmp(edi, 7).unwrap();
        a.je(l).unwrap();
        a.nop().unwrap();
        a.set_label(&mut l).unwrap();
        a.ret().unwrap();
    });
    falta(&faltas(&p, &f, &c), "no se ha visto que importe lo que se decide", BASE + 5);
}
/// La otra salida sí se nota, pero no con los dos valores iguales: `<` y `<=` no se han distinguido.
#[test]
fn una_frontera_sin_efecto_no_es_n2() {
    let (p, f, c) = monta(vec![], |a| {
        let mut l = a.create_label();
        a.mov(eax, edi).unwrap();
        a.cmp(edi, esi).unwrap();
        a.jl(l).unwrap();
        a.mov(eax, esi).unwrap();
        a.set_label(&mut l).unwrap();
        a.ret().unwrap();
    });
    falta(&faltas(&p, &f, &c), "en el valor límite", BASE + 4);
}
/// Lo que se nota sigue siendo N2: ramas, selecciones, llamadas, bucles y mínimos, en los que igualdad y límite dan lo mismo
/// por construcción.
#[test]
fn lo_que_importa_sigue_siendo_n2() {
    type Arma = fn(&mut CodeAssembler);
    let casos: [(&str, Arma); 5] = [
        ("rama", |a| {
            let mut l = a.create_label();
            a.mov(eax, 1).unwrap();
            a.cmp(edi, esi).unwrap();
            a.jl(l).unwrap();
            a.mov(eax, 2).unwrap();
            a.set_label(&mut l).unwrap();
            a.ret().unwrap();
        }),
        ("setcc", |a| { a.xor(eax, eax).unwrap(); a.cmp(rdi, 100).unwrap(); a.setb(al).unwrap(); a.ret().unwrap() }),
        ("mínimo", |a| { a.mov(eax, edi).unwrap(); a.cmp(edi, esi).unwrap(); a.cmovg(eax, esi).unwrap(); a.ret().unwrap() }),
        ("llamada", |a| {
            let mut l = a.create_label();
            a.sub(rsp, 8).unwrap();
            a.test(edi, edi).unwrap();
            a.je(l).unwrap();
            a.call(qword_ptr(RANURA)).unwrap();
            a.set_label(&mut l).unwrap();
            a.xor(eax, eax).unwrap();
            a.add(rsp, 8).unwrap();
            a.ret().unwrap();
        }),
        ("bucle", |a| {
            let (mut l, mut fin) = (a.create_label(), a.create_label());
            a.xor(eax, eax).unwrap();
            a.xor(ecx, ecx).unwrap();
            a.and(esi, 15).unwrap();
            a.set_label(&mut l).unwrap();
            a.cmp(ecx, esi).unwrap();
            a.jge(fin).unwrap();
            a.add(eax, dword_ptr(rdi + rcx * 4)).unwrap();
            a.inc(ecx).unwrap();
            a.jmp(l).unwrap();
            a.set_label(&mut fin).unwrap();
            a.ret().unwrap();
        }),
    ];
    for (n, arma) in casos {
        let (p, f, c) = monta(vec![(Lugar::Entero(0), 32)], arma);
        let v = faltas(&p, &f, &c);
        assert!(v.is_empty(), "{n}: {v:?}\n{}", c.escribir());
    }
}
