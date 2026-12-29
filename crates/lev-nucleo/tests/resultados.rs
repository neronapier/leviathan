//! Qué se recoge de una llamada de la que no se sabe el resultado: el registro que el original usa, y solo ese.
use iced_x86::code_asm::*;
use lev_nucleo::{convenio::*, func::*, generar::*, verificar::*};

/// La imagen empieza en 0, como una biblioteca: el desplazamiento de un campo también es una dirección legible.
const INICIO: u64 = 0x1000;
const RANURA: u64 = 0x4000;
struct Prog(Vec<u8>);
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.0.get(d.checked_sub(INICIO)? as usize..).filter(|c| !c.is_empty()) }
    fn es_funcion(&self, d: u64) -> bool { d == INICIO }
    fn firma(&self, _: u64) -> Option<Firma> { None }
    fn importada(&self, _: u64) -> Option<Firma> { None }
    fn constante(&self, d: u64, _: u8) -> Option<u64> { (d < INICIO).then_some(0) }
    fn convenio(&self) -> &'static Convenio { &SYSV }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> { self.codigo(d).map(|c| c[0]) }
    fn es_ranura(&self, d: u64) -> bool { d == RANURA }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String { format!("fun_{d:x}") }
    fn importada(&self, _: u64) -> String { "ajena".into() }
}
fn igual(cuerpo: impl Fn(&mut CodeAssembler)) -> (Func, String) {
    let mut a = CodeAssembler::new(64).unwrap();
    cuerpo(&mut a);
    let p = Prog(a.assemble(INICIO).unwrap());
    let f = construir(&p, INICIO).unwrap();
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, INICIO, &f, &c, 400);
    let t = c.escribir();
    assert!(r.dif.is_none(), "{:?}\n{t}", r.dif);
    assert!(r.validas >= 30, "solo {} entradas válidas\n{t}", r.validas);
    (f, t)
}
/// `*p = sin(x)`: lo que quede en RAX al volver no es el resultado de nadie.
#[test]
fn el_flotante_de_una_importada_sin_firma() {
    let (f, t) = igual(|a| {
        a.push(rbx).unwrap();
        a.mov(rbx, rdi).unwrap();
        a.movsd_2(xmm0, qword_ptr(rdi)).unwrap();
        a.call(qword_ptr(RANURA)).unwrap();
        a.movsd_2(qword_ptr(rbx), xmm0).unwrap();
        a.pop(rbx).unwrap();
        a.ret().unwrap();
    });
    assert_eq!(f.ret, Ret::Nada, "{t}");
}
/// Lo mismo y `return true`: solo el byte bajo es suyo. También si por otro camino no se llama.
#[test]
fn un_byte_sobre_lo_que_dejo_la_llamada() {
    for con_rama in [false, true] {
        let (f, t) = igual(|a| {
            let (mut calcula, mut fin) = (a.create_label(), a.create_label());
            a.push(rbx).unwrap();
            a.mov(rbx, rsi).unwrap();
            a.movsd_2(xmm0, qword_ptr(rsi)).unwrap();
            if con_rama {
                a.xorpd(xmm1, xmm1).unwrap();
                a.ucomisd(xmm0, xmm1).unwrap();
                a.jb(calcula).unwrap();
                a.sqrtsd(xmm0, xmm0).unwrap();
                a.jmp(fin).unwrap();
            }
            a.set_label(&mut calcula).unwrap();
            a.call(qword_ptr(RANURA)).unwrap();
            a.set_label(&mut fin).unwrap();
            a.movsd_2(qword_ptr(rbx), xmm0).unwrap();
            a.mov(al, 1).unwrap();
            a.pop(rbx).unwrap();
            a.ret().unwrap();
        });
        assert_eq!(f.ret, Ret::Entero(8), "{t}");
        assert!(f.firma("f".into()).sucia, "{t}");
    }
}
/// Un valor que llega en RAX y se usa como `double`: se recoge entero, no de XMM0.
#[test]
fn los_bits_de_un_double_en_rax() {
    igual(|a| {
        a.push(rbx).unwrap();
        a.mov(rbx, rdi).unwrap();
        a.call(qword_ptr(RANURA)).unwrap();
        a.movq(xmm0, rax).unwrap();
        a.addsd(xmm0, xmm0).unwrap();
        a.movsd_2(qword_ptr(rbx), xmm0).unwrap();
        a.pop(rbx).unwrap();
        a.xor(eax, eax).unwrap();
        a.ret().unwrap();
    });
}
/// Se calcula con el resultado entero: lo que haya en XMM0 no se le pasa a la siguiente como si fuera suyo.
#[test]
fn el_registro_vectorial_no_se_pasa_de_una_a_otra() {
    igual(|a| {
        a.push(rbx).unwrap();
        a.mov(rbx, rdi).unwrap();
        // Que la función use su propio XMM0 hacía creer que también lo pasaba a propósito.
        a.addsd(xmm0, xmm0).unwrap();
        a.movsd_2(qword_ptr(rdi), xmm0).unwrap();
        a.call(qword_ptr(RANURA)).unwrap();
        a.lea(rsi, qword_ptr(rax + 33)).unwrap();
        a.mov(rdi, rbx).unwrap();
        a.call(qword_ptr(RANURA)).unwrap();
        a.pop(rbx).unwrap();
        a.ret().unwrap();
    });
}
/// `jmp *v[i].f`: el puntero se lee de una estructura que está en memoria. No es una tabla de saltos.
#[test]
fn llamada_final_por_un_puntero_de_un_vector() {
    let (f, t) = igual(|a| {
        a.mov(rax, qword_ptr(rdi + 40)).unwrap();
        a.movsxd(rcx, esi).unwrap();
        a.shl(rcx, 4).unwrap();
        a.jmp(qword_ptr(rax + rcx + 8)).unwrap();
    });
    assert!(!f.dudas.iter().any(|d| d.contains("salto calculado")), "{:?}\n{t}", f.dudas);
}
