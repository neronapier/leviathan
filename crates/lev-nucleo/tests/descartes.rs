//! Qué entradas puede descartar el verificador y cuáles son una diferencia, en los saltos calculados.
use iced_x86::code_asm::*;
use lev_nucleo::{convenio::*, func::*, generar::*, ir::masc, verificar::*};

const BASE: u64 = 0x40_0000;
struct Prog(Vec<u8>);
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
    fn importada(&self, _: u64) -> Option<Firma> {
        None
    }
    fn constante(&self, d: u64, w: u8) -> Option<u64> {
        let b = self.codigo(d)?.get(..w as usize / 8)?;
        Some(b.iter().rev().fold(0, |a, x| a << 8 | *x as u64) & masc(w))
    }
    fn convenio(&self) -> &'static Convenio {
        &SYSV
    }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> {
        self.codigo(d).map(|c| c[0])
    }
    fn es_ranura(&self, _: u64) -> bool {
        false
    }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String {
        format!("fun_{d:x}")
    }
    fn importada(&self, d: u64) -> String {
        format!("importada_{d:x}")
    }
}
/// `switch (*p & mascara)`, con `p` a un byte y cuatro casos buenos; las demás entradas de la tabla valen `resto`.
fn programa(mascara: i32, resto: impl Fn(u64) -> u64) -> (Prog, u64) {
    let mut a = CodeAssembler::new(64).unwrap();
    let mut t = a.create_label();
    let mut l = [0; 5].map(|_| CodeLabel::default());
    l.iter_mut().for_each(|x| *x = a.create_label());
    a.movzx(edi, byte_ptr(rdi)).unwrap();
    if mascara < 255 {
        a.and(edi, mascara).unwrap();
    }
    a.lea(rcx, ptr(t)).unwrap();
    a.mov(rax, qword_ptr(rcx + rdi * 8)).unwrap();
    let mut salto = a.create_label();
    a.set_label(&mut salto).unwrap();
    a.jmp(rax).unwrap();
    for (k, x) in l.iter_mut().enumerate() {
        // El quinto trozo es código al que ningún caso bueno lleva.
        a.set_label(x).unwrap();
        a.mov(eax, 10 * (k as i32 + 1)).unwrap();
        a.ret().unwrap();
    }
    a.set_label(&mut t).unwrap();
    a.zero_bytes().unwrap();
    let r = a.assemble_options(BASE, iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS).unwrap();
    let ini = r.label_ip(&t).unwrap();
    let mut c = r.inner.code_buffer.clone();
    c.truncate((ini - BASE) as usize);
    let suelto = r.label_ip(&l[4]).unwrap();
    for k in 0..=mascara as usize {
        c.extend(if k < 4 { r.label_ip(&l[k]).unwrap() } else { resto(suelto) }.to_le_bytes());
    }
    (Prog(c), r.label_ip(&salto).unwrap())
}
fn motivos(r: &Resultado) -> String {
    limitaciones(r, 30, 1.0).join("; ")
}

#[test]
fn un_salto_sin_recuperar_es_una_diferencia_y_se_dice_donde() {
    let (p, salto) = programa(3, |_| 0);
    let mut f = construir(&p, BASE).unwrap();
    let r = comparar(&p, BASE, &f, &generar(&f, &p).unwrap(), 200);
    assert!(r.dif.is_none() && motivos(&r).is_empty(), "{r:?}");
    // Como si la tabla no se hubiera sabido leer, y además sin la duda que lo anota.
    let k = f.b.iter().position(|b| matches!(b.fin, FinB::Salto { .. })).expect("sin tabla");
    let FinB::Salto { v, .. } = f.b[k].fin.clone() else { unreachable!() };
    f.b[k].fin = FinB::Indirecto { a: v, sp: v };
    assert!(f.dudas.is_empty());
    let c = generar(&f, &p).unwrap();
    assert!(c.escribir().contains("__builtin_trap"));
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_some(), "{r:?}");
    assert_eq!(r.indefinidos, 0, "no es memoria sin inicializar: {r:?}");
    assert!(motivos(&r).contains(&format!("salto calculado sin resolver en 0x{salto:x}")), "{}", motivos(&r));
}
#[test]
fn un_destino_que_no_es_codigo_se_descarta_y_se_cuenta() {
    let (p, _) = programa(255, |_| 0x1c);
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none() && r.validas >= 30 && r.sin_codigo > 0, "{r:?}\n{}", c.escribir());
    assert!(motivos(&r).contains("no es código"), "{}", motivos(&r));
}
#[test]
fn un_destino_que_es_codigo_no_se_descarta() {
    let (p, _) = programa(255, |suelto| suelto);
    let mut f = construir(&p, BASE).unwrap();
    // El C solo conoce los cuatro primeros casos.
    for b in &mut f.b {
        if let FinB::Salto { casos, .. } = &mut b.fin { casos.truncate(4) }
    }
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_some(), "{r:?}\n{}", c.escribir());
}
#[test]
#[ignore = "pendiente: `casos_abiertos` de func.rs toma el índice de debajo de la máscara"]
fn la_mascara_del_indice_no_se_pierde() {
    // `*p & 7` con cuatro entradas buenas: con *p = 0x9b, el caso es el 3.
    let (p, _) = programa(7, |_| 0x1c);
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none(), "{r:?}\n{}", c.escribir());
}
