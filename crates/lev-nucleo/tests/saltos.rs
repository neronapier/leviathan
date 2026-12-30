//! Casos reducidos de funciones reales en las que el C se apartaba del original.
use iced_x86::code_asm::*;
use lev_nucleo::{convenio::*, func::*, generar::*, ir::masc, verificar::*};

const BASE: u64 = 0x40_0000;
struct Prog {
    cod: Vec<u8>,
    /// Otras funciones conocidas, además de la primera.
    otras: Vec<u64>,
    conv: &'static Convenio,
}
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> {
        self.cod.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty())
    }
    fn es_funcion(&self, d: u64) -> bool {
        d == BASE || self.otras.contains(&d)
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
        self.conv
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
/// Decompila la primera función y exige que se comporte igual en todas las entradas.
fn igual(p: &Prog) -> (Func, String) {
    let f = construir(p, BASE).unwrap();
    let c = generar(&f, p).unwrap();
    let r = comparar(p, BASE, &f, &c, 200);
    let t = c.escribir();
    assert!(r.dif.is_none(), "{:?}\n{t}", r.dif);
    assert!(r.validas >= 30, "solo {} entradas válidas, {:?}\n{t}", r.validas, r.dudas);
    (f, t)
}
/// Añade al final del código una tabla de desplazamientos de 4 bytes relativos a ella misma.
fn con_tabla(mut a: CodeAssembler, tabla: &mut CodeLabel, casos: &[CodeLabel]) -> Vec<u8> {
    a.set_label(tabla).unwrap();
    a.zero_bytes().unwrap();
    let r = a.assemble_options(BASE, iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS).unwrap();
    let t = r.label_ip(tabla).unwrap();
    let mut c = r.inner.code_buffer.clone();
    c.truncate((t - BASE) as usize);
    for x in casos {
        c.extend(((r.label_ip(x).unwrap() as i64 - t as i64) as i32).to_le_bytes());
    }
    c
}
/// Cuatro casos que devuelven valores distintos.
fn casos(a: &mut CodeAssembler, l: &mut [CodeLabel]) {
    for (k, x) in l.iter_mut().enumerate() {
        a.set_label(x).unwrap();
        a.mov(eax, 10 * (k as i32 + 1)).unwrap();
        a.leave().unwrap();
        a.ret().unwrap();
    }
}

#[test]
fn indice_calculado_con_dos_variables() {
    // El límite se comprueba sobre `(b - a) & 31`: probar valores de `b - a` no demuestra nada.
    let mut a = CodeAssembler::new(64).unwrap();
    let (mut t, mut fuera, mut l) = (a.create_label(), a.create_label(), [0; 4].map(|_| CodeLabel::default()));
    l.iter_mut().for_each(|x| *x = a.create_label());
    a.push(rbp).unwrap();
    a.mov(rbp, rsp).unwrap();
    a.sub(esi, edi).unwrap();
    a.and(esi, 31).unwrap();
    a.cmp(esi, 3).unwrap();
    a.ja(fuera).unwrap();
    a.lea(rcx, ptr(t)).unwrap();
    a.movsxd(rax, dword_ptr(rcx + rsi * 4)).unwrap();
    a.add(rax, rcx).unwrap();
    a.jmp(rax).unwrap();
    casos(&mut a, &mut l);
    a.set_label(&mut fuera).unwrap();
    a.xor(eax, eax).unwrap();
    a.leave().unwrap();
    a.ret().unwrap();
    let p = Prog { cod: con_tabla(a, &mut t, &l), otras: vec![], conv: &SYSV };
    let (f, t) = igual(&p);
    assert!(f.dudas.is_empty(), "{:?}\n{t}", f.dudas);
}

#[test]
fn destino_guardado_en_la_pila() {
    for otra in [false, true] {
        // El destino se calcula una vez y se guarda junto a un objeto cuya dirección sale de la función.
        let mut a = CodeAssembler::new(64).unwrap();
        let (mut t, mut sigue, mut fuera) = (a.create_label(), a.create_label(), a.create_label());
        let mut l = [0; 4].map(|_| CodeLabel::default());
        l.iter_mut().for_each(|x| *x = a.create_label());
        a.push(rbp).unwrap();
        a.mov(rbp, rsp).unwrap();
        a.sub(rsp, 0x40).unwrap();
        a.cmp(esi, 3).unwrap();
        a.ja(fuera).unwrap();
        a.mov(esi, esi).unwrap();
        a.lea(rcx, ptr(t)).unwrap();
        a.movsxd(rax, dword_ptr(rcx + rsi * 4)).unwrap();
        a.add(rax, rcx).unwrap();
        a.mov(qword_ptr(rbp - 0x10), rax).unwrap();
        a.lea(rax, ptr(rbp - 0x30)).unwrap();
        a.mov(qword_ptr(rdi), rax).unwrap();
        a.set_label(&mut sigue).unwrap();
        a.dec(edx).unwrap();
        a.test(edx, 0xff).unwrap();
        a.jne(sigue).unwrap();
        a.jmp(qword_ptr(rbp - 0x10)).unwrap();
        casos(&mut a, &mut l);
        a.set_label(&mut fuera).unwrap();
        // Por aquí no se llega al salto: lo que se guarde en el mismo sitio no cuenta.
        if otra { a.mov(qword_ptr(rbp - 0x10), rdx).unwrap() }
        a.xor(eax, eax).unwrap();
        a.leave().unwrap();
        a.ret().unwrap();
        let p = Prog { cod: con_tabla(a, &mut t, &l), otras: vec![], conv: &SYSV };
        let f = construir(&p, BASE).unwrap();
        let t = generar(&f, &p).unwrap().escribir();
        assert!(!f.dudas.contains(SALTO_ABIERTO) && t.contains("switch"), "{:?}\n{t}", f.dudas);
        let r = comparar(&p, BASE, &f, &generar(&f, &p).unwrap(), 200);
        assert!(r.dif.is_none(), "{:?}\n{t}", r.dif);
    }
}

#[test]
fn valor_con_muchos_usos() {
    // `v` se usa en las dos ramas y más de 64 veces en la segunda: tiene que calcularse antes de separarlas.
    let mut a = CodeAssembler::new(64).unwrap();
    let mut otra = a.create_label();
    a.lea(rcx, ptr(rdi + rsi * 4 + 7)).unwrap();
    a.imul_2(rcx, rcx).unwrap();
    a.xor(eax, eax).unwrap();
    a.test(edx, 1).unwrap();
    a.je(otra).unwrap();
    a.lea(rax, ptr(rcx + 5)).unwrap();
    a.xor(rax, rcx).unwrap();
    a.ret().unwrap();
    a.set_label(&mut otra).unwrap();
    for k in 0..100 {
        a.mov(r8, rcx).unwrap();
        a.shr(r8, k % 50 + 1).unwrap();
        a.xor(rax, r8).unwrap();
        a.rol(rax, 3).unwrap();
    }
    a.ret().unwrap();
    igual(&Prog { cod: a.assemble(BASE).unwrap(), otras: vec![], conv: &SYSV });
}

#[test]
fn datos_tras_una_llamada_que_no_vuelve() {
    // Detrás de la última llamada, a una función desconocida, está la tabla: no es código.
    let mut a = CodeAssembler::new(64).unwrap();
    let (mut t, mut fuera, ajena) = (a.create_label(), a.create_label(), BASE + 0x1000);
    let mut l = [0; 4].map(|_| CodeLabel::default());
    l.iter_mut().for_each(|x| *x = a.create_label());
    a.push(rbp).unwrap();
    a.mov(rbp, rsp).unwrap();
    a.cmp(esi, 3).unwrap();
    a.ja(fuera).unwrap();
    a.mov(esi, esi).unwrap();
    a.lea(rcx, ptr(t)).unwrap();
    a.movsxd(rax, dword_ptr(rcx + rsi * 4)).unwrap();
    a.add(rax, rcx).unwrap();
    a.jmp(rax).unwrap();
    casos(&mut a, &mut l);
    a.set_label(&mut fuera).unwrap();
    a.call(ajena).unwrap();
    let p = Prog { cod: con_tabla(a, &mut t, &l), otras: vec![ajena], conv: &SYSV };
    let (f, t) = igual(&p);
    assert!(f.dudas.iter().any(|d| d.contains("no vuelve")), "{:?}\n{t}", f.dudas);
}

#[test]
fn banderas_tras_una_llamada_desconocida() {
    // La condición tras la llamada lee banderas que nadie ha fijado: el caso no prueba nada, pero no diverge.
    let mut a = CodeAssembler::new(64).unwrap();
    let mut x = a.create_label();
    a.push(rbx).unwrap();
    a.test(edi, 3).unwrap();
    a.call(BASE + 0x1000).unwrap();
    a.je(x).unwrap();
    a.inc(eax).unwrap();
    a.set_label(&mut x).unwrap();
    a.pop(rbx).unwrap();
    a.ret().unwrap();
    let p = Prog { cod: a.assemble(BASE).unwrap(), otras: vec![BASE + 0x1000], conv: &SYSV };
    let f = construir(&p, BASE).unwrap();
    let r = comparar(&p, BASE, &f, &generar(&f, &p).unwrap(), 200);
    assert!(r.dif.is_none(), "{:?}", r.dif);
}

#[test]
fn relleno_tras_una_llamada_que_no_vuelve() {
    // Tras la llamada solo hay relleno y empieza otra función, que además salta a la siguiente y esta a ella:
    // antes se caía dentro, y su código salía copiado dos veces.
    let mut a = CodeAssembler::new(64).unwrap();
    let (mut bien, mut f1, mut f2, ajena) = (a.create_label(), a.create_label(), a.create_label(), BASE + 0x1000);
    a.push(rbx).unwrap();
    a.test(edi, edi).unwrap();
    a.jne(bien).unwrap();
    a.call(ajena).unwrap();
    a.nop().unwrap();
    a.nop().unwrap();
    let otra = [f2, f1];
    for (yo, otra) in [&mut f1, &mut f2].into_iter().zip(otra) {
        a.set_label(yo).unwrap();
        a.mov(rax, qword_ptr(rsi + 8)).unwrap();
        a.mov(qword_ptr(rsi + 16), rax).unwrap();
        a.jmp(otra).unwrap();
    }
    a.set_label(&mut bien).unwrap();
    a.lea(eax, ptr(rdi + 1)).unwrap();
    a.pop(rbx).unwrap();
    a.ret().unwrap();
    let r = a.assemble_options(BASE, iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS).unwrap();
    let p = Prog { cod: r.inner.code_buffer.clone(), otras: vec![ajena, r.label_ip(&f1).unwrap(), r.label_ip(&f2).unwrap()], conv: &SYSV };
    let (f, t) = igual(&p);
    let mut vistos = std::collections::HashSet::new();
    for (d, _) in f.b.iter().flat_map(|b| &b.ef) {
        assert!(vistos.insert(*d) && *d < p.otras[1], "{d:x}\n{t}");
    }
    assert!(f.dudas.iter().any(|d| d.contains("no vuelve")), "{:?}\n{t}", f.dudas);
}

/// Código de 32 bits con una función conocida más.
fn en32(f: impl Fn(&mut CodeAssembler)) -> Prog {
    let mut a = CodeAssembler::new(32).unwrap();
    f(&mut a);
    Prog { cod: a.assemble(BASE).unwrap(), otras: vec![], conv: &X86 }
}
#[test]
fn resto_entero_de_una_llamada_flotante() {
    // Como tras `frexp`: se usa D0, y lo que quede en X0 no es un argumento de la llamada siguiente.
    let cod: Vec<u8> = [0xa9bf_7bfdu32, 0x9400_03ff, 0x1e60_2800, 0x9400_03fd, 0xa8c1_7bfd, 0xd65f_03c0].iter().flat_map(|p| p.to_le_bytes()).collect();
    let p = Prog { cod, otras: vec![BASE + 0x1000], conv: &AAPCS64 };
    let (f, t) = igual(&p);
    let usados: Vec<usize> = f.b.iter().flat_map(|b| &b.ef).filter_map(|e| if let Ef::Llamar { args, .. } = &e.1 { Some(args.len()) } else { None }).collect();
    assert_eq!(usados.last(), Some(&1), "{t}");
    assert!(!f.dudas.iter().any(|d| d.contains("dos resultados")), "{t}");
}
#[test]
fn retorno_por_la_pila_de_la_x87() {
    // Un `double` leído tal cual cabe exacto; la suma conserva 80 bits.
    let (f, t) = igual(&en32(|a| {
        a.fld(qword_ptr(esp + 4)).unwrap();
        a.ret().unwrap();
    }));
    assert_eq!(f.ret, Ret::Flotante(64), "{t}");
    let (f, t) = igual(&en32(|a| {
        a.fld(qword_ptr(esp + 4)).unwrap();
        a.fadd(qword_ptr(esp + 12)).unwrap();
        a.ret().unwrap();
    }));
    assert_eq!(f.ret, Ret::Real80, "{t}");
}
#[test]
fn resultado_flotante_de_una_llamada_por_puntero() {
    let (f, t) = igual(&en32(|a| {
        a.sub(esp, 12).unwrap();
        a.call(dword_ptr(esp + 16)).unwrap();
        a.fadd_2(st0, st0).unwrap();
        a.add(esp, 12).unwrap();
        a.ret().unwrap();
    }));
    assert_eq!(f.ret, Ret::Real80, "{t}");
    // Si nadie lo usa, no se devuelve lo que quizá dejó la llamada.
    let (f, t) = igual(&en32(|a| {
        a.sub(esp, 12).unwrap();
        a.call(dword_ptr(esp + 16)).unwrap();
        a.xor(eax, eax).unwrap();
        a.add(esp, 12).unwrap();
        a.ret().unwrap();
    }));
    assert_eq!(f.ret, Ret::Entero(32), "{t}");
}
#[test]
fn resto_sin_repetir() {
    // Un solo `fprem` puede quedarse a medias: ni es `fmodl` ni C2 vale siempre 0.
    let (_, t) = igual(&en32(|a| {
        a.fld(qword_ptr(esp + 12)).unwrap();
        a.fld(qword_ptr(esp + 4)).unwrap();
        a.fprem().unwrap();
        a.fnstsw(ax).unwrap();
        a.fstp(st0).unwrap();
        a.fstp(st0).unwrap();
        a.and(eax, 0x400).unwrap();
        a.ret().unwrap();
    }));
    assert!(!t.contains("return 0;"), "{t}");
}
#[test]
fn resto_en_bucle() {
    // `fprem` repetido mientras C2 sea 1: el bucle desaparece y queda el resto exacto. C2 se mira en AH o con SAHF.
    for sahf in [false, true] {
    let (_, t) = igual(&en32(|a| {
        let mut otra = a.create_label();
        a.fld(qword_ptr(esp + 12)).unwrap();
        a.fld(qword_ptr(esp + 4)).unwrap();
        a.set_label(&mut otra).unwrap();
        a.fprem().unwrap();
        a.fnstsw(ax).unwrap();
        if sahf {
            a.sahf().unwrap();
            a.jp(otra).unwrap();
        } else {
            a.test(ah, 4).unwrap();
            a.jne(otra).unwrap();
        }
        a.fstp(st1).unwrap();
        a.ret().unwrap();
    }));
    assert!(t.contains("fmodl") && !t.contains("while"), "{t}");
    }
}
/// Un byte cambiado en `suma_n` deja una variable que solo se define a partir de sí misma. Sustituirla daba vueltas sin
/// fin y agotaba la memoria del equipo; ahora se recupera, o se dice por qué no.
#[test]
fn una_variable_definida_por_si_misma_no_agota_la_memoria() {
    let cod = vec![
        0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0x7d, 0xe8, 0x89, 0x75, 0xe4, 0xc7, 0x45, 0xf8, 0, 0, 0, 0, 0xc7, 0x45 ^ 0x83, 0xfc, 0, 0, 0, 0, 0xeb, 0x1d, 0x8b, 0x45, 0xfc, 0x48, 0x98, 0x48,
        0x8d, 0x14, 0x85, 0, 0, 0, 0, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x01, 0xd0, 0x8b, 0x00, 0x01, 0x45, 0xf8, 0x83, 0x45, 0xfc, 0x01, 0x8b, 0x45, 0xfc, 0x3b, 0x45, 0xe4, 0x7c, 0xdb, 0x8b,
        0x45, 0xf8, 0x5d, 0xc3,
    ];
    let p = Prog { cod, otras: vec![], conv: &SYSV };
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap();
    let r = comparar(&p, BASE, &f, &c, 200);
    assert!(r.dif.is_none(), "{:?}\n{}", r.dif, c.escribir());
}

#[test]
fn lectura_a_caballo_de_dos_parametros() {
    // Una estructura por valor en la pila, copiada de 8 en 8 bytes desde un campo de 4.
    let mut a = CodeAssembler::new(64).unwrap();
    a.mov(eax, dword_ptr(rsp + 8)).unwrap();
    a.mov(dword_ptr(rdi), eax).unwrap();
    a.mov(rax, qword_ptr(rsp + 12)).unwrap();
    a.mov(qword_ptr(rdi + 8), rax).unwrap();
    a.shr(rax, 32).unwrap();
    a.setne(al).unwrap();
    a.movzx(eax, al).unwrap();
    a.ret().unwrap();
    let (f, t) = igual(&Prog { cod: a.assemble(BASE).unwrap(), otras: vec![], conv: &SYSV });
    assert!(!t.contains("pila_al_entrar") && f.parametros().iter().filter(|p| matches!(p.0, Lugar::Pila(_))).count() == 2, "{t}");
}
/// `switch` sobre un `int` en PowerPC de 64 bits: se comprueban 32 bits y se indexa con 64, porque el convenio lo da extendido.
#[test]
fn el_indice_int_que_llega_extendido_elige_con_32_bits() {
    let ins: [u32; 19] = [
        0x28030003, 0x41810050, 0x3d200040, 0x39290024, 0x78631764, 0x7c691aaa, 0x7c634a14, 0x7c6903a6, 0x4e800420, // lwax y bctr
        0x10, 0x18, 0x20, 0x28, // la tabla
        0x38600007, 0x4e800020, 0x3860000b, 0x4e800020, 0x38600014, 0x4e800020,
    ];
    let cod: Vec<u8> = ins.into_iter().chain([0x3860002d, 0x4e800020, 0x38600000, 0x4e800020]).flat_map(u32::to_le_bytes).collect();
    let (f, c) = igual(&Prog { cod, otras: vec![], conv: &PPC64LE });
    assert!(f.dudas.is_empty() && c.contains("unsigned param_1"), "{:?}\n{c}", f.dudas);
}
/// División por programa de ARM: se salta a mitad del bucle desenrollado, según los ceros que lleve de más el divisor.
#[test]
fn salto_a_mitad_de_un_bucle_desenrollado() {
    // cmp r1, #0; moveq r0, #0; bxeq lr; cmp r0, r1; bhs 1f; mov r0, #0; bx lr; 1: clz r3, r0; clz r2, r1; sub r3, r2, r3; rsbs r3, r3, #31;
    // addne r3, r3, r3, lsl #1; mov r2, #0; addne pc, pc, r3, lsl #2; nop
    let mut ins: Vec<u32> = vec![
        0xe3510000, 0x03a00000, 0x012fff1e, 0xe1500001, 0x2a000001, 0xe3a00000, 0xe12fff1e, 0xe16f3f10, 0xe16f2f11, 0xe0423003, 0xe273301f, 0x10833083, 0xe3a02000, 0x108ff103, 0xe1a00000,
    ];
    // cmp r0, r1, lsl #k; adc r2, r2, r2; subhs r0, r0, r1, lsl #k
    ins.extend((0..32).rev().flat_map(|k| [0xe1500001 | k << 7, 0xe0a22002, 0x20400001 | k << 7]));
    ins.extend([0xe1a00002, 0xe12fff1e]);
    let (f, c) = igual(&Prog { cod: ins.into_iter().flat_map(u32::to_le_bytes).collect(), otras: vec![], conv: &AAPCS32_SUAVE });
    assert!(f.dudas.is_empty() && c.matches("case ").count() == 31 && !c.contains("funcion"), "{:?}\n{c}", f.dudas);
}
/// `switch (*p)` con casos del 5 al 8 y sin comprobar el límite: RISC-V resta el 5 en el desplazamiento de la lectura.
#[test]
fn la_tabla_empieza_donde_dice_su_base() {
    // lbu a2, 0(a0); auipc a1, 0; slli a2, a2, 2; addi a1, a1, 28; add a2, a2, a1; lw a2, -20(a2); add a1, a1, a2; jr a1
    let mut ins: Vec<u32> = vec![0x00054603, 0x00000597, 0x00261613, 0x01c58593, 0x00b60633, 0xfec62603, 0x00c585b3, 0x00058067];
    ins.extend([0x10, 0x18, 0x20, 0x28]);
    ins.extend((1..5).flat_map(|k| [0x0000_0513 | k << 20, 0x0000_8067]));
    let p = Prog { cod: ins.into_iter().flat_map(u32::to_le_bytes).collect(), otras: vec![], conv: &LP64D };
    let f = construir(&p, BASE).unwrap();
    let c = generar(&f, &p).unwrap().escribir();
    assert!((5..9).all(|k| c.contains(&format!("case {k}"))) && c.matches("case ").count() == 4, "{c}");
    assert!(f.dudas.contains(TABLA_ABIERTA), "{:?}", f.dudas);
}
/// La base de la tabla está en la pila y en cada vuelta se vuelve a guardar lo que se acaba de leer: sigue siendo la misma.
/// Si por algún camino se guarda otra cosa, no.
#[test]
fn base_que_se_vuelve_a_guardar_en_la_pila() {
    // `main` alinea la pila, y sus variables cuentan desde ahí.
    for (otra, alinea) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut a = CodeAssembler::new(64).unwrap();
        let (mut t, mut sigue, mut fuera, mut salta) = (a.create_label(), a.create_label(), a.create_label(), a.create_label());
        let mut l = [0; 4].map(|_| CodeLabel::default());
        l.iter_mut().for_each(|x| *x = a.create_label());
        a.push(rbp).unwrap();
        a.mov(rbp, rsp).unwrap();
        if alinea { a.and(rsp, -32).unwrap() }
        a.sub(rsp, 0x40).unwrap();
        let marco = |d: i32| if alinea { rsp + (0x40 - d) } else { rbp - d };
        a.lea(rcx, ptr(t)).unwrap();
        a.mov(qword_ptr(marco(0x10)), rcx).unwrap();
        // La dirección de otro objeto sale de la función: las variables se quedan en la pila.
        a.lea(rax, ptr(marco(0x30))).unwrap();
        a.mov(qword_ptr(rdi), rax).unwrap();
        a.set_label(&mut sigue).unwrap();
        a.mov(rcx, qword_ptr(marco(0x10))).unwrap();
        if otra { a.add(rcx, 1).unwrap() }
        a.mov(qword_ptr(marco(0x10)), rcx).unwrap();
        a.dec(edx).unwrap();
        a.test(edx, 0xff).unwrap();
        a.jne(sigue).unwrap();
        a.cmp(esi, 3).unwrap();
        a.jbe(salta).unwrap();
        a.jmp(fuera).unwrap();
        a.set_label(&mut salta).unwrap();
        a.mov(esi, esi).unwrap();
        a.mov(rcx, qword_ptr(marco(0x10))).unwrap();
        a.movsxd(rax, dword_ptr(rcx + rsi * 4)).unwrap();
        a.add(rax, rcx).unwrap();
        a.jmp(rax).unwrap();
        casos(&mut a, &mut l);
        a.set_label(&mut fuera).unwrap();
        a.xor(eax, eax).unwrap();
        a.leave().unwrap();
        a.ret().unwrap();
        let p = Prog { cod: con_tabla(a, &mut t, &l), otras: vec![], conv: &SYSV };
        let f = construir(&p, BASE).unwrap();
        let c = generar(&f, &p).unwrap();
        let t = c.escribir();
        assert_eq!(f.dudas.contains(SALTO_ABIERTO), otra, "{:?}\n{t}", f.dudas);
        if !otra {
            let r = comparar(&p, BASE, &f, &c, 200);
            assert!(r.dif.is_none() && t.matches("case ").count() == 4, "{:?}\n{t}", r.dif);
        }
    }
}
/// Una llamada final por puntero que resulta llevar a la propia función: el C se llama a sí mismo, y es lo mismo.
#[test]
fn llamada_final_por_puntero_a_si_misma() {
    let mut a = CodeAssembler::new(64).unwrap();
    let mut fin = a.create_label();
    a.and(esi, 7).unwrap();
    a.sub(esi, 1).unwrap();
    a.js(fin).unwrap();
    a.mov(rax, qword_ptr(rdi + 8)).unwrap();
    a.mov(ecx, BASE as i32).unwrap();
    a.test(byte_ptr(rdi), 1).unwrap();
    a.cmovne(rax, rcx).unwrap();
    a.jmp(rax).unwrap();
    a.set_label(&mut fin).unwrap();
    a.xor(eax, eax).unwrap();
    a.ret().unwrap();
    let (_, t) = igual(&Prog { cod: a.assemble(BASE).unwrap(), otras: vec![], conv: &SYSV });
    assert!(t.contains("(funcion"), "{t}");
}
