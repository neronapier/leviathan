//! Comparar otro C con lo ya ejecutado del original da lo mismo que compararlo desde cero, también si está mal.
mod comun;
use comun::muta::mutante;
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

#[test]
fn repetir_da_lo_mismo_que_comparar() {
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
    let (mut iguales, mut malas) = (0, 0);
    for (n, arma) in casos {
        let (p, f, c) = monta(vec![(Lugar::Entero(0), 32)], arma);
        let (r, g) = comparar_grabando(&p, &f, &c, 200);
        assert_eq!(format!("{r:?}"), format!("{:?}", comparar(&p, BASE, &f, &c, 200)), "{n}");
        for (m, que) in std::iter::once((c.clone(), String::new())).chain((0..200).map_while(|k| mutante(&c, k))) {
            let (a, b) = (comparar(&p, BASE, &f, &m, 200), comparar_otro(&p, &f, &m, &g));
            assert_eq!(format!("{a:?}"), format!("{b:?}"), "{n}, {que}:\n{}", m.escribir());
            if a.dif.is_some() { malas += 1 } else { iguales += 1 }
        }
    }
    assert!(iguales >= 5 && malas >= 20, "{iguales} iguales y {malas} distintas");
}

/// Un registro que no es parámetro es en C una variable sin iniciar: si importa, no basta con que coincidan.
#[test]
fn lo_que_hubiera_en_un_registro_no_se_certifica() {
    type Arma = fn(&mut CodeAssembler);
    let casos: [(Arma, bool); 4] = [
        (|a| { a.lea(rax, ptr(rdi + r10)).unwrap(); a.ret().unwrap() }, true),
        (|a| { a.mov(dword_ptr(rdi), r11d).unwrap(); a.ret().unwrap() }, true),
        // Sin declarar en el C dónde está el bloque del hilo.
        (|a| { a.mov(rax, qword_ptr(0x30).fs()).unwrap(); a.ret().unwrap() }, true),
        (|a| { a.lea(rax, ptr(rdi + r10)).unwrap(); a.sub(rax, r10).unwrap(); a.ret().unwrap() }, false),
    ];
    for (k, (arma, importa)) in casos.into_iter().enumerate() {
        let (p, f, c) = monta(vec![], arma);
        let (r, g) = comparar_grabando(&p, &f, &c, 200);
        for r in [&r, &comparar_otro(&p, &f, &c, &g)] {
            assert!(r.dif.is_none(), "{k}: {:?}", r.dif);
            assert_eq!(limitaciones(r, 30, 1.0).iter().any(|x| x.contains("al entrar en registros")), importa, "{k}: {:?}\n{}", limitaciones(r, 30, 1.0), c.escribir());
        }
    }
}
