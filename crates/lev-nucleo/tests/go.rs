//! Convenio de Go: registros propios, varios resultados, argumentos en la pila y prólogo que amplía la pila.
use iced_x86::code_asm::*;
use lev_nucleo::{convenio::*, func::*, generar::*, ir::masc, verificar::*};

const BASE: u64 = 0x40_0000;
/// Donde está la rutina que amplía la pila.
const AMPLIA: u64 = BASE + 0x1000;
struct Prog {
    cod: Vec<u8>,
    conv: &'static Convenio,
    exige: Option<Ret>,
}
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.cod.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty()) }
    fn es_funcion(&self, d: u64) -> bool { d == BASE || d == AMPLIA }
    fn firma(&self, _: u64) -> Option<Firma> { None }
    fn importada(&self, _: u64) -> Option<Firma> { None }
    fn constante(&self, d: u64, w: u8) -> Option<u64> {
        let b = self.codigo(d)?.get(..w as usize / 8)?;
        Some(b.iter().rev().fold(0, |a, x| a << 8 | *x as u64) & masc(w))
    }
    fn convenio(&self) -> &'static Convenio { self.conv }
    fn amplia_pila(&self, d: u64) -> bool { d == AMPLIA }
    fn por_puntero(&self, _: u64) -> bool { false }
    fn retorno_exigido(&self, _: u64) -> Option<Ret> { self.exige }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> { self.codigo(d).map(|c| c[0]) }
    fn es_ranura(&self, _: u64) -> bool { false }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String { format!("fun_{d:x}") }
    fn importada(&self, d: u64) -> String { format!("importada_{d:x}") }
}
fn igual(mut a: CodeAssembler, conv: &'static Convenio, exige: Option<Ret>) -> (Func, String) {
    let p = Prog { cod: a.assemble(BASE).unwrap(), conv, exige };
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 200);
    let t = c.escribir();
    assert!(r.dif.is_none(), "{:?}\n{t}", r.dif);
    assert!(r.validas >= 30, "solo {} entradas válidas, {:?}\n{t}", r.validas, r.dudas);
    (f, t)
}
/// `func f(a, b int) (int, int)` con el prólogo de Go: compara la pila con el límite de la gorrutina (R14+16).
fn con_prologo(cuerpo: impl Fn(&mut CodeAssembler)) -> CodeAssembler {
    let mut a = CodeAssembler::new(64).unwrap();
    let (mut ini, mut amplia) = (a.create_label(), a.create_label());
    a.set_label(&mut ini).unwrap();
    a.cmp(rsp, qword_ptr(r14 + 16)).unwrap();
    a.jbe(amplia).unwrap();
    a.sub(rsp, 24).unwrap();
    cuerpo(&mut a);
    a.add(rsp, 24).unwrap();
    a.ret().unwrap();
    a.set_label(&mut amplia).unwrap();
    a.mov(qword_ptr(rsp + 8), rax).unwrap();
    a.mov(qword_ptr(rsp + 16), rbx).unwrap();
    a.call(AMPLIA).unwrap();
    a.mov(rax, qword_ptr(rsp + 8)).unwrap();
    a.mov(rbx, qword_ptr(rsp + 16)).unwrap();
    a.jmp(ini).unwrap();
    a
}

#[test]
fn varios_resultados_y_prologo() {
    let a = con_prologo(|a| {
        a.mov(rcx, rax).unwrap();
        a.add(rax, rbx).unwrap();
        a.sub(rcx, rbx).unwrap();
        a.mov(rbx, rcx).unwrap();
    });
    let (f, t) = igual(a, &GO_X64, Some(Ret::Varios(2, 0)));
    assert_eq!(f.ret, Ret::Varios(2, 0), "{t}");
    assert_eq!(f.parametros().len(), 2, "el límite de la pila no es un parámetro\n{t}");
    assert!(!t.contains(&format!("fun_{AMPLIA:x}")), "ampliar la pila no es parte de la función\n{t}");
    assert!(f.dudas.is_empty(), "{:?}\n{t}", f.dudas);
}
/// El prólogo guarda dos registros de argumentos: lo que haya en el tercero es un resto, y usarlo es una duda.
#[test]
fn un_registro_que_no_es_argumento_da_una_duda() {
    let a = con_prologo(|a| { a.add(rax, rcx).unwrap(); });
    let (f, t) = igual(a, &GO_X64, Some(Ret::Entero(64)));
    assert!(f.dudas.iter().any(|d| d.contains("no es de sus argumentos")), "{:?}\n{t}", f.dudas);
    // La parte alta de un resultado de 8 bits no la mira nadie.
    let a = con_prologo(|a| {
        a.cmp(rax, rbx).unwrap();
        a.sete(cl).unwrap();
        a.mov(rax, rcx).unwrap();
    });
    let (f, t) = igual(a, &GO_X64, Some(Ret::Entero(64)));
    assert!(f.dudas.is_empty(), "{:?}\n{t}", f.dudas);
}
/// ABI0: los argumentos y el resultado van en la pila de quien llama, y se accede a ellos por su dirección.
#[test]
fn argumentos_y_resultado_en_la_pila() {
    let mut a = CodeAssembler::new(64).unwrap();
    a.mov(rax, qword_ptr(rsp + 8)).unwrap();
    a.imul_2(rax, qword_ptr(rsp + 16)).unwrap();
    a.mov(qword_ptr(rsp + 24), rax).unwrap();
    a.ret().unwrap();
    let (f, t) = igual(a, &GO_X64_PILA, None);
    assert_eq!(f.ret, Ret::Nada, "{t}");
    assert_eq!(f.parametros().len(), 1, "{t}");
    assert!(t.contains("param_1 + 16"), "el resultado se escribe en el marco de quien llama\n{t}");
}
/// Con más de 200 variables de pila, su número no puede coincidir con el de un parámetro de la pila.
#[test]
fn muchas_variables_no_pisan_un_parametro() {
    let mut a = CodeAssembler::new(64).unwrap();
    a.sub(rsp, 8 * 300).unwrap();
    // El argumento se guarda en el hueco que hay encima de la dirección de retorno, como hace Go.
    a.mov(qword_ptr(rsp + 8 * 301), rax).unwrap();
    for k in 0..300 {
        a.mov(rcx, qword_ptr(rbx + 8 * (k % 4))).unwrap();
        a.lea(rcx, qword_ptr(rcx + k)).unwrap();
        a.mov(qword_ptr(rsp + 8 * k), rcx).unwrap();
    }
    a.xor(ecx, ecx).unwrap();
    for k in 0..300 {
        a.imul_3(rcx, rcx, 3).unwrap();
        a.add(rcx, qword_ptr(rsp + 8 * k)).unwrap();
    }
    a.mov(rdx, qword_ptr(rsp + 8 * 301)).unwrap();
    a.mov(qword_ptr(rdx), rcx).unwrap();
    a.add(rsp, 8 * 300).unwrap();
    a.ret().unwrap();
    igual(a, &GO_X64, None);
}
/// Un índice con bits tapados por una máscara: los casos son los del índice, no los de la variable de partida.
#[test]
fn indice_de_salto_con_mascara() {
    let mut a = CodeAssembler::new(64).unwrap();
    let mut tabla = a.create_label();
    let mut casos: Vec<CodeLabel> = (0..4).map(|_| a.create_label()).collect();
    let mut otro = a.create_label();
    a.mov(ecx, 0xffff_efffu32).unwrap();
    a.and(rcx, rax).unwrap();
    a.dec(rcx).unwrap();
    a.cmp(rcx, 3).unwrap();
    a.ja(otro).unwrap();
    a.lea(rdx, qword_ptr(tabla)).unwrap();
    a.movsxd(rcx, dword_ptr(rdx + rcx * 4)).unwrap();
    a.add(rcx, rdx).unwrap();
    a.jmp(rcx).unwrap();
    for (k, c) in casos.iter_mut().enumerate() {
        a.set_label(c).unwrap();
        a.mov(eax, 10 + k as i32).unwrap();
        a.ret().unwrap();
    }
    a.set_label(&mut otro).unwrap();
    a.xor(eax, eax).unwrap();
    a.ret().unwrap();
    a.set_label(&mut tabla).unwrap();
    a.zero_bytes().unwrap();
    let r = a.assemble_options(BASE, iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS).unwrap();
    let t = r.label_ip(&tabla).unwrap();
    let mut cod = r.inner.code_buffer.clone();
    cod.truncate((t - BASE) as usize);
    for x in &casos { cod.extend(((r.label_ip(x).unwrap() as i64 - t as i64) as i32).to_le_bytes()) }
    let p = Prog { cod, conv: &GO_X64, exige: Some(Ret::Entero(64)) };
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 400);
    assert!(r.dif.is_none(), "{:?}\n{}", r.dif, c.escribir());
    assert!(!f.dudas.iter().any(|d| d.contains("muestreo")), "{:?}\n{}", f.dudas, c.escribir());
}
