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
    fn convenio(&self) -> &'static Convenio { &SYSV }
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
    let p = Prog { cod: r.inner.code_buffer, dirs, firmas: Default::default(), exigidos: Default::default() };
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
        let p = Prog { cod: vec![], dirs: (0..6).collect(), firmas: Default::default(), exigidos: Default::default() };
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
            Some(Resumen { firma, zona: false, llama: if d == 0 { vec![] } else { vec![0] }, retornos_usados, real: (Real::Quiza, vec![]), quiza: 0, puestos: vec![], fija_segundo: false, pisa_real: false, niega: vec![] })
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
