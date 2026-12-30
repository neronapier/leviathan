//! Una sola firma por función en todo el programa, deducida de su código y de quienes la llaman.
use iced_x86::code_asm::*;
use lev_nucleo::{convenio::*, func::*, generar::*, ir::masc, programa::{estabilizar, estabilizar_con, resumir, Resumen}};
use rustc_hash::FxHashMap;
use std::sync::RwLock;

const BASE: u64 = 0x40_0000;
struct Prog {
    cod: Vec<u8>,
    dirs: Vec<u64>,
    firmas: RwLock<FxHashMap<u64, Firma>>,
    exigidos: RwLock<FxHashMap<u64, Ret>>,
    conv: &'static Convenio,
    exportada: Option<u64>,
}
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.cod.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty()) }
    fn es_funcion(&self, d: u64) -> bool { self.dirs.contains(&d) }
    fn firma(&self, d: u64) -> Option<Firma> { self.firmas.read().unwrap().get(&d).cloned() }
    fn importada(&self, _: u64) -> Option<Firma> { None }
    fn retorno_exigido(&self, d: u64) -> Option<Ret> { self.exigidos.read().unwrap().get(&d).copied() }
    fn constante(&self, d: u64, w: u8) -> Option<u64> {
        let b = self.codigo(d)?.get(..w as usize / 8)?;
        Some(b.iter().rev().fold(0, |a, x| a << 8 | *x as u64) & masc(w))
    }
    fn convenio(&self) -> &'static Convenio { self.conv }
    fn exportada(&self, d: u64) -> bool { self.exportada == Some(d) }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String { format!("f{}", self.dirs.iter().position(|x| *x == d).unwrap_or(99)) }
    fn importada(&self, d: u64) -> String { format!("imp_{d:x}") }
}
/// Dos funciones: la llamada (`f0`) y quien la llama (`f1`). Devuelve el programa con las firmas ya estables.
fn dos(llamada: impl Fn(&mut CodeAssembler), llama: impl Fn(&mut CodeAssembler, CodeLabel)) -> Prog {
    let mut a = CodeAssembler::new(64).unwrap();
    let (mut f0, mut f1) = (a.create_label(), a.create_label());
    a.set_label(&mut f0).unwrap();
    llamada(&mut a);
    a.set_label(&mut f1).unwrap();
    llama(&mut a, f0);
    let r = a.assemble_options(BASE, iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS).unwrap();
    let dirs = vec![r.label_ip(&f0).unwrap(), r.label_ip(&f1).unwrap()];
    let p = Prog { cod: r.inner.code_buffer, dirs, firmas: Default::default(), exigidos: Default::default(), conv: &SYSV, exportada: None };
    assert!(estabilizar(&p, &p.dirs, |d| p.funcion(d), &p.firmas, &p.exigidos) < 50);
    p
}
fn texto(p: &Prog, k: usize) -> (Func, String) {
    let f = construir(p, p.dirs[k]).unwrap();
    // La definición y lo que ven quienes llaman son la misma firma.
    assert_eq!(p.firma(p.dirs[k]).unwrap().ret, f.ret, "f{k}");
    let c = generar(&f, p).unwrap().escribir();
    (f, c)
}

#[test]
fn dos_decimales_van_en_xmm0_y_xmm1() {
    let p = dos(
        |a| { a.movapd(xmm2, xmm0).unwrap(); a.addsd(xmm0, xmm1).unwrap(); a.subsd(xmm2, xmm1).unwrap(); a.movapd(xmm1, xmm2).unwrap(); a.ret().unwrap() },
        |a, f| { a.sub(rsp, 8).unwrap(); a.call(f).unwrap(); a.mulsd(xmm0, xmm1).unwrap(); a.add(rsp, 8).unwrap(); a.ret().unwrap() },
    );
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::ParFlot, "{c}");
    assert!(c.contains("return (par_doble){"), "{c}");
    let (f, c) = texto(&p, 1);
    assert_eq!(f.ret, Ret::Flotante(64), "{c}");
    assert!(!f.dudas.contains(RETORNO_DUDOSO), "{:?}", f.dudas);
}
#[test]
fn recoger_lo_que_no_devuelve_deja_la_duda() {
    // Termina en una llamada desconocida, así que no fija XMM0; quien la llama lo usa como si trajera un resultado.
    let p = dos(
        |a| { a.sub(rsp, 8).unwrap(); a.call(qword_ptr(rdi)).unwrap(); a.xor(eax, eax).unwrap(); a.add(rsp, 8).unwrap(); a.ret().unwrap() },
        |a, f| { a.sub(rsp, 8).unwrap(); a.call(f).unwrap(); a.addsd(xmm0, xmm0).unwrap(); a.add(rsp, 8).unwrap(); a.ret().unwrap() },
    );
    assert!(matches!(texto(&p, 0).0.ret, Ret::Entero(_)));
    let (f, c) = texto(&p, 1);
    assert!(f.dudas.contains(RETORNO_DUDOSO), "{:?}\n{c}", f.dudas);
    // El registro se lee con el tipo con que se usa: ninguna conversión de valor por medio.
    assert!(c.contains("(double (*)("), "{c}");
}
#[test]
fn un_resto_en_rdx_no_es_un_segundo_resultado() {
    // Como `Option<u64>`: sin valor, RDX se queda con lo que hubiera dejado la llamada.
    let p = dos(
        |a| { a.mov(dword_ptr(rdi), 1).unwrap(); a.ret().unwrap() },
        |a, f| {
            let mut fin = a.create_label();
            a.push(rbx).unwrap(); a.mov(rbx, rdi).unwrap(); a.call(f).unwrap(); a.xor(eax, eax).unwrap();
            a.cmp(dword_ptr(rbx), 0).unwrap(); a.je(fin).unwrap(); a.mov(rdx, qword_ptr(rbx + 8)).unwrap(); a.mov(eax, 1).unwrap();
            a.set_label(&mut fin).unwrap(); a.pop(rbx).unwrap(); a.ret().unwrap()
        },
    );
    assert_eq!(texto(&p, 0).0.ret, Ret::Nada);
}
#[test]
fn variadica_sin_registros_vectoriales() {
    // `int f(int n, ...)` de gcc -O2 cuando solo lee enteros: guarda RSI..R9 seguidos y recorre también la pila.
    let p = dos(
        |a| {
            a.sub(rsp, 0x48).unwrap();
            for (k, r) in [rsi, rdx, rcx, r8, r9].into_iter().enumerate() { a.mov(qword_ptr(rsp + 0x18 + 8 * k as i32), r).unwrap() }
            let (mut mas, mut pila, mut fin) = (a.create_label(), a.create_label(), a.create_label());
            a.lea(rcx, qword_ptr(rsp + 0x50)).unwrap(); a.xor(eax, eax).unwrap(); a.mov(edx, 8).unwrap();
            a.set_label(&mut mas).unwrap(); a.cmp(edx, 0x2f).unwrap(); a.ja(pila).unwrap();
            a.mov(esi, edx).unwrap(); a.add(edx, 8).unwrap(); a.add(eax, dword_ptr(rsp + rsi + 0x10)).unwrap();
            a.sub(edi, 1).unwrap(); a.jne(mas).unwrap(); a.jmp(fin).unwrap();
            a.set_label(&mut pila).unwrap(); a.add(eax, dword_ptr(rcx)).unwrap(); a.add(rcx, 8).unwrap(); a.sub(edi, 1).unwrap(); a.jne(pila).unwrap();
            a.set_label(&mut fin).unwrap(); a.add(rsp, 0x48).unwrap(); a.ret().unwrap()
        },
        |a, f| {
            a.sub(rsp, 8).unwrap();
            for (r, k) in [(edi, 7), (esi, 1), (edx, 2), (ecx, 3), (r8d, 4), (r9d, 5)] { a.mov(r, k).unwrap() }
            a.xor(eax, eax).unwrap(); a.push(77).unwrap(); a.push(66).unwrap(); a.call(f).unwrap(); a.add(rsp, 24).unwrap(); a.ret().unwrap()
        },
    );
    let f = p.firma(p.dirs[0]).unwrap();
    assert!(f.variadica);
    assert_eq!(f.params, [(Lugar::Entero(0), 32)]);
    let c = texto(&p, 1).1;
    assert!(c.contains("f0(7, 1, 2, 3, 4, 5, 66, 77)"), "{c}");
}
/// `f0` la llaman cinco. `f1` la usa siempre como un real; las demás solo votan al ver que lo es, así que sus votos llegan
/// después de la primera votación. Ganan ellas, y da igual en qué orden lleguen las funciones.
#[test]
fn los_votos_tardios_cuentan_en_cualquier_orden() {
    let vota = |orden: &[u64], contrarias: u64| {
        let p = Prog { cod: vec![], dirs: (0..6).collect(), firmas: Default::default(), exigidos: Default::default(), conv: &SYSV, exportada: None };
        let resumen = |d: u64| {
            let ret = if d == 0 { p.retorno_exigido(0).unwrap_or(Ret::Entero(64)) } else { Ret::Nada };
            let real = matches!(p.firma(0).unwrap().ret, Ret::Flotante(_));
            let retornos_usados = match d {
                0 => vec![],
                1 => vec![(0, Ret::Flotante(64))],
                _ if d < 2 + contrarias && real => vec![(0, Ret::Entero(64))],
                _ if d < 2 + contrarias && p.retorno_exigido(0).is_some() => vec![(0, Ret::Entero(64))],
                _ => vec![],
            };
            let firma = Firma { nombre: p.funcion(d), params: vec![], ret, variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: false };
            Some(Resumen { firma, zona: false, llama: if d == 0 { vec![] } else { vec![0] }, retornos_usados, real: (Real::Quiza, vec![]), quiza: 0, puestos: vec![], fija_segundo: false, pisa_real: false, ambigua: false, pasa: vec![], recoge: vec![], niega: vec![] })
        };
        assert!(estabilizar_con(&p, orden, &|d| p.funcion(d), &p.firmas, &p.exigidos, &resumen) < 50);
        p.firma(0).unwrap().ret
    };
    let mut orden: Vec<u64> = (0..6).collect();
    for k in 0..720usize {
        // Todas las permutaciones, por su número.
        let (mut resto, mut n) = ((0..6).collect::<Vec<u64>>(), k);
        orden.iter_mut().for_each(|x| { let m = resto.len(); *x = resto.remove(n % m); n /= m; });
        assert_eq!(vota(&orden, 4), Ret::Entero(64), "{orden:?}");
        assert_eq!(vota(&orden, 0), Ret::Flotante(64), "{orden:?}");
    }
}
/// Lo que deja en XMM0 una llamada que devuelve un entero no es un resultado; salvo que se reenvíe todo lo que ella devuelva,
/// que no dice si es un entero o un real.
#[test]
fn reenviar_una_llamada_no_descarta_un_real() {
    let pisa = |propio: bool| {
        let p = dos(
            |a| { a.pxor(xmm0, xmm0).unwrap(); a.mov(eax, edi).unwrap(); a.ret().unwrap() },
            |a, f| { a.sub(rsp, 8).unwrap(); a.call(f).unwrap(); if propio { a.mov(eax, 7).unwrap(); } a.add(rsp, 8).unwrap(); a.ret().unwrap() },
        );
        assert!(matches!(p.firma(p.dirs[0]).unwrap().ret, Ret::Entero(_)));
        resumir(&p, p.dirs[1], p.funcion(p.dirs[1])).unwrap().pisa_real
    };
    assert!(pisa(true));
    assert!(!pisa(false));
}

/// Un programa de ARM64: cada función, con sus instrucciones ya codificadas.
fn arm64(funs: &[&[u32]], exportada: Option<usize>) -> Prog { palabras(funs, exportada, &AAPCS64) }
fn palabras(funs: &[&[u32]], exportada: Option<usize>, conv: &'static Convenio) -> Prog {
    let (mut cod, mut dirs) = (vec![], vec![]);
    for f in funs {
        dirs.push(BASE + cod.len() as u64);
        f.iter().for_each(|i| cod.extend(i.to_le_bytes()));
    }
    let p = Prog { cod, exportada: exportada.map(|k| dirs[k]), dirs, firmas: Default::default(), exigidos: Default::default(), conv };
    assert!(estabilizar(&p, &p.dirs, |d| p.funcion(d), &p.firmas, &p.exigidos) < 50);
    p
}
const RET: u32 = 0xd65f03c0;
/// `bl` de la instrucción `de` a la `a`, contadas desde el principio.
const fn bl(de: i32, a: i32) -> u32 { 0x94000000 | (a - de) as u32 & 0x3ffffff }
const ABRE: u32 = 0xa9be7bfd; // stp x29, x30, [sp, -32]!
const CIERRA: u32 = 0xa8c27bfd; // ldp x29, x30, [sp], 32
const GUARDA: u32 = 0xf9000fe0; // str x0, [sp, 24]
const REPONE: u32 = 0xf9400fe0; // ldr x0, [sp, 24]
const PONE: u32 = 0xb9000001; // str w1, [x0]

#[test]
fn repone_su_parametro_tras_una_llamada_y_lo_devuelve() {
    // `void *f0(void *p) { f1(p, 7); return p; }`: nadie lee ya x0, así que solo puede ser el resultado.
    let p = arm64(&[&[ABRE, GUARDA, 0x528000e1, bl(3, 7), REPONE, CIERRA, RET], &[PONE, RET]], None);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::Entero(64), "{c}");
    assert!(!f.dudas.contains(DEVUELVE_PROPIO), "{c}");
    // Y `f1`, cuyo resultado se tira, no devuelve nada.
    let (f, c) = texto(&p, 1);
    assert_eq!(f.ret, Ret::Nada, "{c}");
    assert!(!f.dudas.contains(DEVUELVE_PROPIO), "{c}");
}
#[test]
fn repone_su_real_tras_una_llamada_y_lo_devuelve() {
    // `double f0(double x) { f1(); return x; }`
    let mut a = CodeAssembler::new(64).unwrap();
    let (mut f0, mut f1) = (a.create_label(), a.create_label());
    a.set_label(&mut f0).unwrap();
    a.sub(rsp, 24).unwrap(); a.movsd_2(qword_ptr(rsp + 8), xmm0).unwrap(); a.call(f1).unwrap();
    a.movsd_2(xmm0, qword_ptr(rsp + 8)).unwrap(); a.add(rsp, 24).unwrap(); a.ret().unwrap();
    a.set_label(&mut f1).unwrap();
    a.mov(dword_ptr(0x50_0000), 1).unwrap(); a.ret().unwrap();
    let r = a.assemble_options(BASE, iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS).unwrap();
    let dirs = vec![r.label_ip(&f0).unwrap(), r.label_ip(&f1).unwrap()];
    let p = Prog { cod: r.inner.code_buffer, dirs, firmas: Default::default(), exigidos: Default::default(), conv: &SYSV, exportada: None };
    estabilizar(&p, &p.dirs, |d| p.funcion(d), &p.firmas, &p.exigidos);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::Flotante(64), "{c}");
}
/// Un `void` que solo usa su puntero acaba igual que otro que lo devuelve: sin nadie que lo aclare, se devuelve lo que queda
/// en el registro, que es fiel en los dos casos, y consta que quizá no devolvía nada.
#[test]
fn no_se_sabe_si_devuelve_el_parametro_que_no_toca() {
    let duda = |p: &Prog, k: usize| { let (f, c) = texto(p, k); assert!(!f.dudas.contains(DEVUELVE_PROPIO), "{c}"); (f.ret, f.quiza, c) };
    let (r, d, c) = duda(&arm64(&[&[PONE, RET]], None), 0);
    assert!(r == Ret::Entero(64) && d, "{c}");
    // Quien la llama tira el resultado: guarda 0 y lo devuelve.
    let tira: &[u32] = &[ABRE, bl(3, 0), 0xd2800000, CIERRA, RET];
    let (r, d, c) = duda(&arm64(&[&[PONE, RET], tira], None), 0);
    assert!(r == Ret::Nada && !d, "{c}");
    // Pero, si también pueden llamarla desde fuera, no se han visto todas.
    let (r, d, c) = duda(&arm64(&[&[PONE, RET], tira], Some(0)), 0);
    assert!(r == Ret::Entero(64) && d, "{c}");
    // Quien la llama lee después x0, que `f0` no toca: puede ser el resultado, o que quien compiló lo supiera intacto.
    let (r, d, c) = duda(&arm64(&[&[PONE, RET], &[ABRE, bl(3, 0), 0xb9400000, CIERRA, RET]], None), 0);
    assert!(r == Ret::Entero(64) && d, "{c}");
    // Si `f0` pierde x0 y lo repone, quien lo lee usa el resultado: `*(int *)f0(p, x)`.
    let repuesta: &[u32] = &[0xaa0003e2, 0xd2800000, 0xaa0203e0, PONE, RET];
    let (r, d, c) = duda(&arm64(&[repuesta], None), 0);
    assert!(r == Ret::Entero(64) && d, "{c}");
    let (r, d, c) = duda(&arm64(&[repuesta, &[ABRE, bl(6, 0), 0xb9400000, CIERRA, RET]], None), 0);
    assert!(r == Ret::Entero(64) && !d, "{r:?} {d} {c}");
    // Quien la llama vuelve con lo que ella deje: la duda es de las dos.
    let p = arm64(&[&[PONE, RET], &[ABRE, bl(3, 0), CIERRA, RET]], None);
    assert!(duda(&p, 0).1 && duda(&p, 1).1, "{}", duda(&p, 1).2);
}
/// Que quien llama lea XMM0 no convierte en resultado lo que ya había ahí: `f0` ni lo repone ni lo usa.
#[test]
fn lo_que_no_es_suyo_no_se_devuelve_aunque_lo_pidan() {
    let mut a = CodeAssembler::new(64).unwrap();
    let (mut f0, mut f1, mut l) = (a.create_label(), a.create_label(), a.create_label());
    a.set_label(&mut f0).unwrap();
    a.test(edi, edi).unwrap(); a.je(l).unwrap();
    a.sub(rsp, 8).unwrap(); a.call(rsi).unwrap(); a.add(rsp, 8).unwrap(); a.ret().unwrap();
    a.set_label(&mut l).unwrap();
    a.ret().unwrap();
    a.set_label(&mut f1).unwrap();
    a.sub(rsp, 8).unwrap(); a.call(f0).unwrap(); a.mulsd(xmm0, xmm0).unwrap(); a.add(rsp, 8).unwrap(); a.ret().unwrap();
    let r = a.assemble_options(BASE, iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS).unwrap();
    let dirs = vec![r.label_ip(&f0).unwrap(), r.label_ip(&f1).unwrap()];
    let p = Prog { cod: r.inner.code_buffer, dirs, firmas: Default::default(), exigidos: Default::default(), conv: &SYSV, exportada: None };
    estabilizar(&p, &p.dirs, |d| p.funcion(d), &p.firmas, &p.exigidos);
    let (f, c) = texto(&p, 0);
    assert!(f.ret == Ret::Nada && f.parametros().iter().all(|x| !matches!(x.0, Lugar::Flotante(_))), "{:?} {c}", f.ret);
}

/// Funciones de x86 de 32 bits, una tras otra; `dir` es la de cada una.
fn x86(funs: &[&dyn Fn(&mut CodeAssembler, &[CodeLabel])]) -> Prog {
    let mut a = CodeAssembler::new(32).unwrap();
    let mut ets: Vec<CodeLabel> = funs.iter().map(|_| a.create_label()).collect();
    for (k, f) in funs.iter().enumerate() {
        let copia = ets.clone();
        a.set_label(&mut ets[k]).unwrap();
        f(&mut a, &copia);
    }
    let r = a.assemble_options(BASE, iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS).unwrap();
    let dirs = ets.iter().map(|f| r.label_ip(f).unwrap()).collect();
    let p = Prog { cod: r.inner.code_buffer, dirs, firmas: Default::default(), exigidos: Default::default(), conv: &X86, exportada: None };
    estabilizar(&p, &p.dirs, |d| p.funcion(d), &p.firmas, &p.exigidos);
    p
}
#[test]
#[cfg(feature = "ampliado")]
fn un_float_en_la_x87_no_es_un_double() {
    let p = x86(&[&|a, _| { a.fld(dword_ptr(esp + 4)).unwrap(); a.ret().unwrap() }]);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::Flotante(32), "{c}");
}
/// `double f(double x) { double r = g(x); if (r > 0) errno = 1; return r; }`, sin conocer `g`: lo que se usa de ella es su
/// resultado, y sigue en la x87 al volver.
#[test]
#[cfg(feature = "ampliado")]
fn el_real_de_una_desconocida_que_se_usa_se_devuelve() {
    let p = x86(&[&|a, _| {
        a.sub(esp, 12).unwrap(); a.call(ecx).unwrap(); a.fld(st0).unwrap(); a.fstp(qword_ptr(0x50_0000)).unwrap(); a.add(esp, 12).unwrap(); a.ret().unwrap()
    }]);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::Real80, "{c}");
}
/// Una estructura devuelta por dirección (`ret 4`): EAX es esa dirección, y EDX un resto aunque quien llama lo lea.
#[test]
fn quien_devuelve_una_estructura_no_devuelve_edx() {
    let p = x86(&[
        &|a, _| {
            a.push(ebx).unwrap(); a.mov(ebx, dword_ptr(esp + 8)).unwrap(); a.call(ecx).unwrap();
            a.mov(dword_ptr(ebx), eax).unwrap(); a.mov(dword_ptr(ebx + 4), edx).unwrap();
            a.mov(eax, ebx).unwrap(); a.pop(ebx).unwrap(); a.ret_1(4).unwrap()
        },
        &|a, f| {
            a.push(0x50_0000).unwrap(); a.call(f[0]).unwrap();
            a.mov(dword_ptr(0x50_0010), eax).unwrap(); a.mov(dword_ptr(0x50_0014), edx).unwrap(); a.ret().unwrap()
        },
    ]);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::Entero(32), "{c}");
}
/// `(*tabla[i].f)(x)` como última acción: la tabla es de punteros a función, no de los casos de un `switch`.
#[test]
fn llamada_final_por_una_tabla_de_funciones() {
    // movz x9, #0x40, lsl #16; add x9, x9, #0x18; ldr x10, [x9, x0, lsl #3]; mov x0, x1; br x10; nop
    let p = arm64(&[&[0xd2a00809, 0x91006129, 0xf860792a, 0xaa0103e0, 0xd61f0140, 0xd503201f], &[0x400028, 0, 0x400030, 0], &[0x8b000000, RET], &[0xcb0003e0, RET]], None);
    let (f, c) = texto(&p, 0);
    assert!(!f.dudas.contains(SALTO_ABIERTO) && !c.contains("trap"), "{:?}\n{c}", f.dudas);
}
const O32: lev_nucleo::mips::Modo = lev_nucleo::mips::Modo { x64: false, mayor: false, fr: false, nan2008: false };
/// Quien llama solo usa media palabra de un `double`: recogerlo en un `float` convertiría su valor.
#[test]
fn media_palabra_de_un_double_no_lo_convierte() {
    // add.d $f0, $f12, $f12; jr $31; nop. Y: bal f0; nop; sw de $f0 en 0x500000.
    let p = palabras(&[&[0x462c6000, 0x03e00008, 0], &[0x27bdffe0, 0xafbf001c, 0x0411fffa, 0, 0x3c020050, 0xe4400000, 0x8fbf001c, 0x03e00008, 0x27bd0020]], None, de_mips(O32, false));
    assert_eq!(texto(&p, 0).0.ret, Ret::Flotante(64));
    let (_, c) = texto(&p, 1);
    assert!(c.contains("double r"), "{c}");
}
/// `f0` consta como entera y quien la llama usa media palabra de $f0: la conversión de la llamada también dice `float`.
#[test]
fn media_palabra_de_otra_funcion_no_se_convierte() {
    // mtc1 $4, $f0; jr $31; addiu $2, $4, 1. Y: bal f0; nop; sw de $f0 en 0x500000; return 7.
    let p = palabras(&[&[0x44840000, 0x03e00008, 0x24820001], &[0x27bdffe0, 0xafbf001c, 0x0411fffa, 0, 0x3c030050, 0xe4600000, 0x8fbf001c, 0x24020007, 0x03e00008, 0x27bd0020]], None, de_mips(O32, false));
    p.firmas.write().unwrap().values_mut().for_each(|f| f.ret = Ret::Entero(32));
    let (_, c) = texto(&p, 1);
    assert!(c.contains("float (*)") && !c.contains("double"), "{c}");
}
/// En o32 un `float` deja como estaba la otra mitad de $f0: nadie la ha puesto, así que no es un `double`.
#[test]
fn media_palabra_de_f0_es_un_float() {
    let conv = de_mips(O32, false);
    // mul.s $f0, $f12, $f12; jr $31; nop
    let cuadrado: &[u32] = &[0x460c6002, 0x03e00008, 0];
    let (f, c) = texto(&palabras(&[cuadrado], None, conv), 0);
    assert_eq!(f.ret, Ret::Flotante(32), "{c}");
    // Tras una llamada, la otra mitad es la que ella dejara: bal f0; nop; add.s $f0, $f0, $f0.
    let (f, c) = texto(&palabras(&[cuadrado, &[0x27bdffe0, 0xafbf001c, 0x0411fffa, 0, 0x46000000, 0x8fbf001c, 0x03e00008, 0x27bd0020]], None, conv), 1);
    assert_eq!(f.ret, Ret::Flotante(32), "{c}");
    // Pero cambiar la mitad baja de un `double` propio no lo convierte: mov.d $f0, $f12; mtc1 $0, $f0; jr $31; nop.
    let (f, c) = texto(&palabras(&[&[0x46206006, 0x44800000, 0x03e00008, 0]], None, conv), 0);
    assert_eq!(f.ret, Ret::Flotante(64), "{c}");
}
/// Con `-fPIC`, en PowerPC de 32 bits precede a cada función la distancia a `.got2`. Tras una llamada que no vuelve es un dato.
#[test]
fn el_dato_tras_una_llamada_que_no_vuelve_en_powerpc() {
    // cmpwi r3, 0; beq 1f; blr; 1: bl f1; .long 0x63468. Y f1: b f1.
    let p = Prog {
        cod: [0x2c030000u32, 0x41820008, 0x4e800020, 0x48000009, 0x00063468, 0x48000000].into_iter().flat_map(u32::to_be_bytes).collect(),
        dirs: vec![BASE, BASE + 20], firmas: Default::default(), exigidos: Default::default(), conv: &PPC32, exportada: None,
    };
    let f = construir(&p, BASE).unwrap();
    assert_eq!(f.instrucciones.len(), 4);
}
/// `int f(int n, ...)` en PowerPC de 32 bits: guarda r4-r10 seguidos y apunta también a los argumentos de la pila.
#[test]
fn variadica_de_powerpc_de_32_bits() {
    let cod: Vec<u8> = [
        0x9421ffc0u32, 0x90810014, 0x90a10018, 0x90c1001c, 0x90e10020, 0x91010024, 0x91210028, 0x9141002c, // stwu; stw r4..r10
        0x38a10048, 0x90a10030, 0x38a10010, 0x90a10034, 0x80610014, 0x38210040, 0x4e800020,
    ].into_iter().flat_map(u32::to_be_bytes).collect();
    let p = Prog { cod, dirs: vec![BASE], firmas: Default::default(), exigidos: Default::default(), conv: &PPC32, exportada: None };
    estabilizar(&p, &p.dirs, |d| p.funcion(d), &p.firmas, &p.exigidos);
    let f = p.firma(BASE).unwrap();
    assert!(f.variadica && f.params.len() == 1, "{:?}", f.params);
}
/// De una llamada desconocida se usa el entero: lo que dejara en XMM0 es un resto, aunque quien llama lea ahí y en otra
/// salida siga el real que recibió.
#[test]
fn de_una_desconocida_se_devuelve_el_entero_o_el_real() {
    let p = dos(
        |a| {
            let mut l = a.create_label();
            a.movsd_2(qword_ptr(rdi + 16), xmm0).unwrap(); a.cmp(dword_ptr(rdi), 0).unwrap(); a.jne(l).unwrap();
            a.push(rbx).unwrap(); a.mov(rbx, rdi).unwrap(); a.call(qword_ptr(rdi + 8)).unwrap(); a.mov(qword_ptr(rbx), rax).unwrap(); a.pop(rbx).unwrap(); a.ret().unwrap();
            a.set_label(&mut l).unwrap(); a.ret().unwrap()
        },
        |a, f| { a.sub(rsp, 8).unwrap(); a.call(f).unwrap(); a.addsd(xmm0, xmm0).unwrap(); a.add(rsp, 8).unwrap(); a.ret().unwrap() },
    );
    let (f, c) = texto(&p, 0);
    assert!(!matches!(f.ret, Ret::Flotante(_)), "{c}");
}
/// `return x ? (float)(d * d) : 1.0f;` en o32: la otra mitad de $f0 es la del producto, y la constante no la hace suya.
#[test]
fn un_float_constante_sobre_medio_double_sigue_siendo_float() {
    // beqz $6, 1f; mul.d $f0, $f12, $f12; jr $31; cvt.s.d $f0, $f0; 1: lui $2, 0x3f80; jr $31; mtc1 $2, $f0
    let p = palabras(&[&[0x10c00003, 0x462c6002, 0x03e00008, 0x46200020, 0x3c023f80, 0x03e00008, 0x44820000]], None, de_mips(O32, false));
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::Flotante(32), "{c}");
}
/// Nadie las llama directamente, así que solo su código dice que devuelven algo: un valor que se copia al registro de retorno y
/// que nadie lee. Que por un camino al que no se llega ese valor sea un resto no lo desmiente (`pcache1Fetch` de sqlite).
#[test]
fn lo_que_se_pone_para_devolverlo_se_devuelve() {
    // f0: blr x1; cbz w0, 1f; ldr x9, [x0]; 1: mov x0, x9; ret. f1: cbz x2, 1f; b f0; 1: mov x0, #0; ret.
    let f0 = [ABRE, 0xd63f0020, 0x34000040, 0xf9400009, CIERRA, 0xaa0903e0, RET];
    let p = arm64(&[&f0, &[0xb4000042, 0x17fffff8, 0xd2800000, RET]], None);
    for k in 0..2 {
        let (f, c) = texto(&p, k);
        assert_eq!(f.ret, Ret::Entero(64), "{c}");
    }
}
/// x86 de 32 bits: `void f0(int n, const char *t, ...) { f1(n, t, ap); }`. Los argumentos sin nombre se recogen donde los
/// pone quien la llama, también un `double`, y un registro que solo alinea la pila no es uno de ellos.
#[test]
fn las_variadicas_propias_de_32_bits_reciben_todo() {
    let p = x86(&[
        &|a, f| {
            a.lea(eax, dword_ptr(esp + 12)).unwrap(); a.push(eax).unwrap(); a.push(dword_ptr(esp + 12)).unwrap(); a.push(dword_ptr(esp + 12)).unwrap();
            a.call(f[1]).unwrap(); a.add(esp, 12).unwrap(); a.ret().unwrap()
        },
        &|a, _| {
            a.mov(eax, dword_ptr(esp + 12)).unwrap(); a.mov(edx, dword_ptr(esp + 4)).unwrap(); a.mov(eax, dword_ptr(eax)).unwrap();
            a.add(eax, dword_ptr(esp + 8)).unwrap(); a.mov(dword_ptr(edx), eax).unwrap(); a.ret().unwrap()
        },
        &|a, f| {
            a.sub(esp, 8).unwrap(); a.fld(qword_ptr(0x50_0000)).unwrap(); a.fstp(qword_ptr(esp)).unwrap(); a.push(77).unwrap(); a.push(0x50_0100).unwrap(); a.push(dword_ptr(esp + 20)).unwrap();
            a.call(f[0]).unwrap(); a.add(esp, 20).unwrap(); a.ret().unwrap()
        },
        &|a, f| {
            a.push(ecx).unwrap(); a.push(ecx).unwrap(); a.push(0x50_0100).unwrap(); a.push(dword_ptr(esp + 16)).unwrap();
            a.call(f[0]).unwrap(); a.add(esp, 16).unwrap(); a.ret().unwrap()
        },
    ]);
    let f = p.firma(p.dirs[0]).unwrap();
    assert!(f.variadica && f.params.iter().map(|x| x.0).eq([Lugar::Pila(4), Lugar::Pila(8)]), "{f:?}");
    let args = |k: usize| construir(&p, p.dirs[k]).unwrap().b.iter().flat_map(|b| &b.ef).find_map(|e| if let Ef::Llamar { args, .. } = &e.1 { Some(args.len()) } else { None }).unwrap();
    #[cfg(feature = "ampliado")]
    assert_eq!(args(2), 4, "{}", texto(&p, 2).1);
    let (f, c) = texto(&p, 3);
    assert!(args(3) == 2 && f.parametros().len() == 1, "{c}");
}
/// La mitad alta de un resultado de 64 bits va en EDX: si se pone y nadie la lee, es para devolverla.
#[test]
fn la_mitad_alta_que_nadie_recoge_se_devuelve() {
    let p = x86(&[
        &|a, _| { a.mov(eax, dword_ptr(esp + 4)).unwrap(); a.mov(edx, dword_ptr(esp + 8)).unwrap(); a.add(eax, 1).unwrap(); a.adc(edx, 0).unwrap(); a.mov(edx, edx).unwrap(); a.ret().unwrap() },
        // Aquí EDX es un borrador.
        &|a, _| { a.mov(edx, dword_ptr(esp + 4)).unwrap(); a.mov(eax, dword_ptr(edx)).unwrap(); a.ret().unwrap() },
        &|a, _| { a.mov(eax, dword_ptr(esp + 4)).unwrap(); a.imul_2(eax, eax).unwrap(); a.pop(edx).unwrap(); a.push(edx).unwrap(); a.ret().unwrap() },
    ]);
    for (k, r) in [Ret::Entero(64), Ret::Entero(32), Ret::Entero(32)].into_iter().enumerate() {
        let (f, c) = texto(&p, k);
        assert_eq!(f.ret, r, "{c}");
    }
}
/// Un parámetro que no se usa ocupa un sitio de la pila, no dos, y un `double` llega como los bits que son.
#[test]
fn los_parametros_de_32_bits_ocupan_su_sitio() {
    let p = x86(&[&|a, _| { a.mov(eax, dword_ptr(esp + 8)).unwrap(); a.and(eax, 32).unwrap(); a.ret().unwrap() }]);
    let c = texto(&p, 0).1;
    assert!(!c.contains("64_t param"), "{c}");
}
/// `(*t)(a, b, 7)` sin tocar `a` ni `b`, que siguen en sus registros: si se pone el tercero, los dos primeros se pasan.
#[test]
fn a_una_desconocida_le_llega_lo_que_no_se_toca() {
    // stp x29, x30, [sp, #-16]!; movz x9, #0x50, lsl #16; ldr x9, [x9, #0x100]; mov x2, #7; blr x9; ldp x29, x30, [sp], #16; ret
    let p = arm64(&[&[0xa9bf7bfd, 0xd2a00a09, 0xf9408129, 0xd28000e2, 0xd63f0120, 0xa8c17bfd, RET]], None);
    let (f, c) = texto(&p, 0);
    let n = f.b.iter().flat_map(|b| &b.ef).find_map(|e| if let Ef::Llamar { args, .. } = &e.1 { Some(args.len()) } else { None });
    assert!(n == Some(3) && f.parametros().iter().take(2).all(|x| x.1 > 0), "{n:?} {c}");
}
/// Dos bucles que comparten el final de una llamada, como en un intérprete: cada uno baja la pila por su cuenta y sube
/// después de unirse. Los parámetros se siguen leyendo de donde están, y no de un sitio que depende de por dónde se llegó.
#[test]
fn la_pila_sigue_a_la_misma_altura_tras_unir_bucles() {
    let p = x86(&[
        &|a, f| {
            let (mut uno, mut dos, mut junta) = (a.create_label(), a.create_label(), a.create_label());
            a.push(ebx).unwrap(); a.xor(ebx, ebx).unwrap(); a.sub(esp, 8).unwrap();
            a.set_label(&mut uno).unwrap();
            a.mov(eax, dword_ptr(esp + 16)).unwrap(); a.cmp(dword_ptr(eax), 0).unwrap(); a.jz(dos).unwrap();
            a.sub(esp, 12).unwrap(); a.push(eax).unwrap(); a.jmp(junta).unwrap();
            a.set_label(&mut dos).unwrap();
            a.inc(ebx).unwrap(); a.sub(esp, 12).unwrap(); a.push(dword_ptr(esp + 32)).unwrap();
            a.set_label(&mut junta).unwrap();
            a.call(f[1]).unwrap(); a.add(esp, 16).unwrap(); a.add(ebx, eax).unwrap(); a.cmp(ebx, 100).unwrap(); a.jl(uno).unwrap();
            a.cmp(ebx, 200).unwrap(); a.jl(dos).unwrap();
            a.mov(eax, ebx).unwrap(); a.add(esp, 8).unwrap(); a.pop(ebx).unwrap(); a.ret().unwrap()
        },
        &|a, _| { a.mov(eax, dword_ptr(esp + 4)).unwrap(); a.mov(eax, dword_ptr(eax)).unwrap(); a.ret().unwrap() },
    ]);
    let (f, c) = texto(&p, 0);
    assert!(f.parametros().len() == 2 && !c.contains("marco"), "{c}");
}
/// `*(long long *)p = (unsigned)&local;`: gcc extiende el signo de un puntero de 32 bits, y la mitad alta tiene que ser 0.
#[test]
fn las_direcciones_de_32_bits_no_tienen_signo() {
    let p = x86(&[&|a, f| {
        a.sub(esp, 12).unwrap(); a.mov(eax, esp).unwrap(); a.movd(xmm0, eax).unwrap(); a.mov(ecx, dword_ptr(esp + 16)).unwrap();
        a.movq(qword_ptr(ecx), xmm0).unwrap(); a.push(eax).unwrap(); a.call(f[1]).unwrap(); a.add(esp, 16).unwrap(); a.ret().unwrap()
    }, &|a, _| { a.mov(eax, dword_ptr(esp + 4)).unwrap(); a.mov(dword_ptr(eax), 5).unwrap(); a.ret().unwrap() }]);
    let c = texto(&p, 0).1;
    assert!(c.contains("= (uint64_t)(uintptr_t)&marco"), "{c}");
}
/// `f1` usa EDX como borrador en un camino y por el otro lo deja como estaba; `f0` la llama dos veces. Ni `f1` recibe nada en
/// EDX ni `f0` recoge de ahí lo que le pasa la segunda vez.
#[test]
fn dos_funciones_no_se_dan_la_razon_sobre_edx() {
    let p = x86(&[&|a, f| {
        a.push(ebx).unwrap(); a.mov(ebx, dword_ptr(esp + 8)).unwrap();
        for _ in 0..3 { a.push(ebx).unwrap(); a.call(f[1]).unwrap(); a.add(esp, 4).unwrap(); a.add(ebx, eax).unwrap(); }
        a.mov(eax, ebx).unwrap(); a.pop(ebx).unwrap(); a.ret().unwrap()
    }, &|a, _| {
        let mut fin = a.create_label();
        a.mov(eax, dword_ptr(esp + 4)).unwrap(); a.cmp(dword_ptr(eax), 0).unwrap(); a.jz(fin).unwrap();
        a.cmp(dword_ptr(eax + 4), 9).unwrap(); a.setg(dl).unwrap(); a.cmp(dword_ptr(eax + 8), 9).unwrap(); a.setg(dh).unwrap(); a.or(dl, dh).unwrap(); a.jz(fin).unwrap();
        a.mov(edx, dword_ptr(0x50_0000)).unwrap(); a.mov(dword_ptr(eax), edx).unwrap();
        a.set_label(&mut fin).unwrap(); a.mov(eax, dword_ptr(eax + 12)).unwrap(); a.ret().unwrap()
    }]);
    for k in 0..2 {
        let (f, c) = texto(&p, k);
        assert!(f.ret == Ret::Entero(32) && f.parametros().len() == 1, "{:?} {c}", f.ret);
    }
}
/// Los dos registros que deja una función de biblioteca en 32 bits se recogen como un entero de 64. Con una estructura, `f`
/// recibiría por delante la dirección donde dejarla.
#[test]
fn en_32_bits_dos_registros_no_son_una_estructura() {
    let p = x86(&[&|a, f| {
        let mut fin = a.create_label();
        a.call(f[1]).unwrap(); a.mov(ecx, eax).unwrap(); a.test(edx, edx).unwrap(); a.jz(fin).unwrap(); a.mov(dword_ptr(0x50_0010), edx).unwrap();
        a.set_label(&mut fin).unwrap(); a.mov(dword_ptr(0x50_0014), ecx).unwrap(); a.ret().unwrap()
    }, &|a, _| { a.jmp(dword_ptr(0x50_0000)).unwrap() }]);
    p.firmas.write().unwrap().insert(p.dirs[1], Firma { nombre: "strlen".into(), params: vec![], ret: Ret::Entero(32), variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: false });
    let c = generar(&construir(&p, p.dirs[0]).unwrap(), &p).unwrap().escribir();
    assert!(!c.contains("(par64 (*)") && c.contains("en_par("), "{c}");
}
/// De una función que acaba en un salto que no se sabe a dónde va no se conoce la firma: quien la llama le pasa lo que deja
/// puesto y recoge lo que usa. Dada por una sin argumentos ni resultado, el C la llamaba vacía, se quedaba con el real de
/// antes y no avisaba.
#[test]
fn un_salto_sin_resolver_deja_la_firma_sin_saber() {
    let p = arm64(&[&[ABRE, 0xd28000e1, 0xd28000a0, bl(3, 8), 0xd2a00a09, 0xfd000120, CIERRA, RET], &[0xd2c40010, 0xd61f0200]], None);
    let (f, c) = texto(&p, 0);
    let n = f.b.iter().flat_map(|b| &b.ef).find_map(|e| if let Ef::Llamar { args, .. } = &e.1 { Some(args.len()) } else { None });
    assert!(n == Some(2) && f.parametros().is_empty() && !f.dudas.is_empty(), "{n:?} {:?} {c}", f.dudas);
}
/// `return x == 5 ? 1 : 114;` con el 114 puesto por la misma condición por la que después se salta, como hace un bloque IT de
/// Thumb: lo que hubiera antes en EAX no cuenta.
#[test]
fn lo_elegido_por_la_condicion_del_salto_ya_se_sabe() {
    let p = dos(
        |a| {
            let mut l = a.create_label();
            a.mov(ecx, 114).unwrap(); a.cmp(edi, 5).unwrap(); a.cmovne(eax, ecx).unwrap(); a.jne(l).unwrap(); a.mov(eax, 1).unwrap();
            a.set_label(&mut l).unwrap(); a.ret().unwrap()
        },
        |a, f| { a.sub(rsp, 8).unwrap(); a.call(f).unwrap(); a.add(eax, 1).unwrap(); a.add(rsp, 8).unwrap(); a.ret().unwrap() },
    );
    let (f, c) = texto(&p, 0);
    assert!(f.ret == Ret::Entero(32) && c.contains("114") && !c.contains("registro") && !c.contains("indefinido"), "{c}");
}
/// `return x != x ? NAN : x * x;`, con el NAN puesto a través de W0: que esa constante siga allí no la hace el resultado.
#[test]
fn la_constante_de_paso_de_un_real_no_es_un_entero_devuelto() {
    // fcmp s0, s0; b.vs 1f; mov w0, #0x3f800000; fmul s0, s0, s0; ret; 1: mov w0, #0x7fc00000; fmov s0, w0; ret
    let p = arm64(&[&[0x1e202000, 0x54000086, 0x52a7f000, 0x1e200800, RET, 0x52aff800, 0x1e270000, RET]], None);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::Flotante(32), "{c}");
    // Comparar con el menor `double` normal, de un solo bit: mov x0, 1 << 52; fmov d1, x0; fcmp d0, d1; b.vs 1f; fmul d0, d0, d0; ret; 1: fadd d0, d0, d0; ret
    let p = arm64(&[&[0xd2e00200, 0x9e670001, 0x1e612000, 0x54000066, 0x1e600800, RET, 0x1e602800, RET]], None);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::Flotante(64), "{c}");
    // Con un cero o un uno, en cambio, puede ser el resultado.
    let p = arm64(&[&[0x1e202000, 0x54000086, 0x52800000, 0x1e200800, RET, 0x52800020, 0x1e270000, RET]], None);
    let (f, c) = texto(&p, 0);
    assert!(matches!(f.ret, Ret::Entero(_)), "{c}");
}
/// En SPARC V9 cada posición tiene su sitio: hasta la decimosexta, un real va en su registro, y un entero, de la séptima en adelante, en la pila.
#[test]
fn los_reales_de_sparc_tras_el_sexto_argumento() {
    // faddd %f0, %f12, %f0. Y: ldx [%sp + 2047 + 128 + 56], %o0; std %f12, [%o0].
    let (suma, guarda) = ([0x81c3e008, 0x81a0084c], [0xd05ba8b7, 0x81c3e008, 0xd93a2000]);
    let p = palabras(&[&suma.map(u32::swap_bytes), &guarda.map(u32::swap_bytes)], None, &SPARC64);
    let (f, c) = texto(&p, 0);
    assert_eq!((f.ret, f.parametros().len()), (Ret::Flotante(64), 7), "{c}");
    assert!(c.contains("return param_1 + param_7"), "{c}");
    let (f, c) = texto(&p, 1);
    assert_eq!(f.parametros()[6..], [(Lugar::Flotante(6), 64), (Lugar::Pila(184), 64)], "{c}");
    // Una variable que en un camino no se ha puesto no es el noveno parámetro: if (%o1) %f16 = %f0 + %f0; return %f0 + %f16.
    let p = palabras(&[&[0x02ca4003u32, 0x01000000, 0xa1a00840, 0x81c3e008, 0x81a00850].map(u32::swap_bytes)], None, &SPARC64);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.parametros().len(), 2, "{c}");
}
/// En SPARC un `float` deja sin poner la mitad baja de %d0: si pasa en una salida, lo que devuelve otra función también lo es.
#[test]
fn un_float_de_sparc_junto_a_otra_llamada() {
    // fadds %f1, %f3, %f0. Y: if (%i2) return f0(); return (*%i3)(); Y otra que guarda en [%i0] el %f0 de la segunda.
    let suma = [0x81c3e008, 0x81a04823];
    let dos = [0x9de3bf50, 0x02ce8006, 0x01000000, 0x7ffffffb, 0x01000000, 0x81c7e008, 0x81e80000, 0x9fc6e000, 0x01000000, 0x81c7e008, 0x81e80000];
    let usa = [0x9de3bf50, 0x7ffffff4, 0x01000000, 0xc1262000, 0x81c7e008, 0x81e80000];
    let p = palabras(&[&suma.map(u32::swap_bytes), &dos.map(u32::swap_bytes), &usa.map(u32::swap_bytes)], None, &SPARC64);
    let (f, c) = texto(&p, 1);
    assert_eq!(f.ret, Ret::Flotante(32), "{c}");
}
/// Mirar el signo de un `float` que devuelve otra función no lo convierte a `double`.
#[test]
fn el_signo_de_un_float_devuelto() {
    // fmul s0, s0, s0; ret. Y: bl f0; fmov w1, s0; tst w1, 0x80000000; b.eq +8; fadd s0, s0, s0; repone y vuelve.
    let p = arm64(&[&[0x1e200800, RET], &[ABRE, bl(3, 0), 0x1e260001, 0x7201003f, 0x54000040, 0x1e202800, CIERRA, RET]], None);
    let (f, c) = texto(&p, 1);
    assert_eq!(f.ret, Ret::Flotante(32), "{c}");
    assert!(!c.contains("double"), "{c}");
}
/// Una variádica guarda los ocho registros antes de que se sepa que lo es. Dos funciones que se llaman entre sí no se quedan
/// con los argumentos que pareció pedir al principio.
#[test]
fn las_recursivas_no_heredan_los_registros_de_una_variadica() {
    // `f(a, b, ...)` de gcc: monta su va_list, la copia, guarda q0-q7 y x2-x7 y llama a vf(a, b, &copia).
    let f: &[u32] = &[0xa9b07bfd, 0x128005e9, 0x12800fe8, 0x910003fd, 0x910343ea, 0x910403eb, 0xa9032feb, 0xf90023ea, 0x290923e9, 0xa9432fea, 0xa9012fea, 0xa94427e8, 0xa90227e8, 0x3d8017e0, 0x3d801be1, 0x3d801fe2, 0x3d8023e3, 0x3d8027e4, 0x3d802be5, 0x3d802fe6, 0x3d8033e7, 0xa90d0fe2, 0x910043e2, 0xa90e17e4, 0xa90f1fe6, bl(25, 28), 0xa8d07bfd, RET];
    let vf: &[u32] = &[0xf9400448, 0xb9801849, 0xf8696900, 0x8b010000, RET];
    // g(a): si a no es 0, h(a); si lo es, f(a, 7). h(a): g(a).
    let g: &[u32] = &[ABRE, 0xb4000060, bl(35, 41), 0x14000003, 0xd28000e1, bl(38, 0), CIERRA, RET];
    let p = arm64(&[f, vf, g, &[ABRE, bl(42, 33), CIERRA, RET]], None);
    let n = |k: usize| { let (f, c) = texto(&p, k); (f.parametros().iter().filter(|x| x.1 > 0).count(), f.variadica(), c) };
    let (v, g, h) = (n(0), n(2), n(3));
    assert!(v.1, "{}", v.2);
    assert!(g.0 == 1 && h.0 == 1, "{} {}", g.2, h.2);
}
/// Un camino por el que se pisa el valor que vigila la pila deja las comparaciones en el C. Ese valor tiene que ser uno solo:
/// una variable sin iniciar puede dar otro en cada lectura, y la función terminaba en `__stack_chk_fail`.
#[test]
fn el_valor_que_vigila_la_pila_es_siempre_el_mismo() {
    let p = dos(
        |a| {
            let mut l = a.create_label();
            a.sub(rsp, 24).unwrap(); a.mov(rax, qword_ptr(0x28).fs()).unwrap(); a.mov(qword_ptr(rsp + 8), rax).unwrap();
            a.test(edi, edi).unwrap(); a.jz(l).unwrap(); a.mov(qword_ptr(rsp + 8), 5).unwrap();
            a.set_label(&mut l).unwrap(); a.mov(rax, qword_ptr(0x28).fs()).unwrap(); a.xor(eax, eax).unwrap(); a.mov(rcx, qword_ptr(0x28).fs()).unwrap();
            a.cmp(rcx, qword_ptr(rsp + 8)).unwrap(); a.setne(al).unwrap(); a.mov(dword_ptr(rsi), eax).unwrap(); a.add(rsp, 24).unwrap(); a.ret().unwrap()
        },
        |a, _| { a.ret().unwrap() },
    );
    let c = texto(&p, 0).1;
    assert!(c.contains(" = 0; /* valor que vigila la pila */"), "{c}");
}
/// x86 de 32 bits: `(*t)(fd, p[esp+4], n)` con `fd` y `n` recibidos en EAX y EDX. Nada más que esa llamada los usa, y no son relleno:
/// detrás de EAX hay otro argumento. Se perdían, y quien la llamaba salía en N2 pasando ceros (`seekAndWriteFd` de sqlite).
#[test]
fn un_registro_en_la_pila_con_otro_detras_es_un_argumento() {
    let p = x86(&[
        &|a, _| {
            a.sub(esp, 12).unwrap(); a.push(edx).unwrap(); a.push(eax).unwrap(); a.push(dword_ptr(esp + 24)).unwrap(); a.push(eax).unwrap();
            a.call(dword_ptr(0x50_0000)).unwrap(); a.add(esp, 28).unwrap(); a.ret().unwrap()
        },
        &|a, f| { a.mov(eax, dword_ptr(esp + 4)).unwrap(); a.mov(edx, 9).unwrap(); a.push(5).unwrap(); a.call(f[0]).unwrap(); a.add(esp, 4).unwrap(); a.ret().unwrap() },
    ]);
    let n = construir(&p, p.dirs[0]).unwrap().b.iter().flat_map(|b| &b.ef).find_map(|e| if let Ef::Llamar { args, .. } = &e.1 { Some(args.len()) } else { None });
    let (f, c) = texto(&p, 0);
    assert!(n == Some(4) && f.parametros().len() == 3, "{c}");
}
/// En SPARC V9 un `long double` vuelve en %d0 y %d2: quien usa los dos no se queda solo con el primero.
#[test]
fn las_dos_mitades_de_un_real_en_sparc() {
    // %f0 += %f4; %f2 += %f6. Y otra que lo llama y guarda los dos resultados en [%i0].
    let suma = [0x81a00844u32, 0x81c3e008, 0x85a08846];
    let usa = [0x9de3bf50u32, 0x7ffffffc, 0x01000000, 0xc13e2000, 0xc53e2008, 0x81c7e008, 0x81e80000];
    let p = palabras(&[&suma.map(u32::swap_bytes), &usa.map(u32::swap_bytes)], None, &SPARC64);
    let (f, c) = texto(&p, 0);
    assert_eq!(f.ret, Ret::ParFlot, "{c}");
    let (f, c) = texto(&p, 1);
    assert!(!f.dudas.contains(RETORNO_DUDOSO), "{:?}\n{c}", f.dudas);
}
/// Lo que se pone en el segundo registro real y no lee nadie es para devolverlo, aunque no se vea ninguna llamada.
#[test]
fn dos_reales_puestos_a_proposito() {
    let una = |c: &[u32]| {
        let p = palabras(&[&c.iter().map(|x| x.swap_bytes()).collect::<Vec<_>>()], Some(0), &SPARC64);
        let (f, c) = texto(&p, 0);
        (f.ret, f.dudas, c)
    };
    const VUELVE: u32 = 0x81c3e008;
    // %f0 = [%o0]; %f2 = [%o0 + 8].
    let (r, _, c) = una(&[0xc11a2000, VUELVE, 0xc51a2008]);
    assert_eq!(r, Ret::ParFlot, "{c}");
    // `conj`: el primero vuelve como llegó y el segundo, con el signo cambiado.
    let (r, _, c) = una(&[VUELVE, 0x85a000c2]);
    assert_eq!(r, Ret::ParFlot, "{c}");
    // Una carga adelantada a un salto: %f0 += %f0; if (%o0) %f0 += [%o1].
    let (r, d, c) = una(&[0x81a00840, 0x02ca0003, 0xc51a6000, 0x81a00842, VUELVE, 0x01000000]);
    assert!(r == Ret::Flotante(64) && !d.iter().any(|x| x.contains("reales")), "{d:?}\n{c}");
    // Una suma que solo está por sus excepciones: if (%o0) %f2 = %f0 + %f0; return %f0 + %f0.
    let (r, d, c) = una(&[0x02ca0003, 0x01000000, 0x85a00840, VUELVE, 0x81a00840]);
    assert!(r == Ret::Flotante(64) && !d.iter().any(|x| x.contains("reales")), "{d:?}\n{c}");
    // Con un tercero en %f4 la firma se queda corta, y se dice.
    let (_, d, c) = una(&[0xc11a2000, 0xc51a2008, VUELVE, 0xc91a2010]);
    assert!(d.iter().any(|x| x.contains("tres reales")), "{d:?}\n{c}");
}
