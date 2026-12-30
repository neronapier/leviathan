//! Llamadas que pasan por la PLT para llegar a una función del propio programa.
use iced_x86::code_asm::*;
use lev_nucleo::{c::*, convenio::*, func::*, generar::*, verificar::*};

const BASE: u64 = 0x40_0000;
const PLT: u64 = 0x40_1000;
const PROPIA: u64 = 0x40_2000;
/// El segundo campo: si se sabe adónde lleva el trampolín.
struct Prog(Vec<u8>, bool);
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> {
        self.0.get(d.checked_sub(BASE)? as usize..).filter(|c| !c.is_empty())
    }
    fn es_funcion(&self, d: u64) -> bool {
        d == BASE || d == PROPIA || self.1 && d == PLT
    }
    fn destino(&self, d: u64) -> u64 {
        if self.1 && d == PLT { PROPIA } else { d }
    }
    /// `uint64_t propia(uint64_t, uint64_t)`
    fn firma(&self, d: u64) -> Option<Firma> {
        (self.destino(d) == PROPIA).then(|| Firma { nombre: "propia".into(), params: vec![(Lugar::Entero(0), 64), (Lugar::Entero(1), 64)], ret: Ret::Entero(64), variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: false })
    }
    fn importada(&self, _: u64) -> Option<Firma> {
        None
    }
    fn constante(&self, _: u64, _: u8) -> Option<u64> {
        None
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
        if d == PROPIA { "propia".into() } else { format!("fun_{d:x}") }
    }
    fn importada(&self, d: u64) -> String {
        format!("importada_{d:x}")
    }
}
fn programa(final_: bool) -> Vec<u8> {
    let mut a = CodeAssembler::new(64).unwrap();
    a.mov(esi, 7).unwrap();
    if final_ {
        a.jmp(PLT).unwrap();
    } else {
        a.sub(rsp, 8).unwrap();
        a.call(PLT).unwrap();
        a.add(rsp, 8).unwrap();
        a.add(rax, 1).unwrap();
        a.ret().unwrap();
    }
    a.assemble(BASE).unwrap()
}
#[test]
fn se_llama_a_la_funcion_y_no_al_trampolin() {
    for cola in [false, true] {
        let p = Prog(programa(cola), true);
        let f = construir(&p, BASE).unwrap();
        let mut c = generar(&f, &p).unwrap();
        let t = c.escribir();
        assert!(t.contains("propia(") && t.contains(", 7)") && !t.contains("fun_401000"), "{t}");
        let r = comparar(&p, BASE, &f, &c, 100);
        assert!(r.dif.is_none() && r.validas >= 30, "{r:?}\n{t}");
        // Llamar a otra función se sigue notando.
        fn cambia(v: &mut [S]) -> usize {
            v.iter_mut().map(|s| if let S::Llama { a: a @ Dest::Func(..), .. } = s { *a = Dest::Func(PROPIA + 16, "otra".into()); 1 } else { 0 }).sum()
        }
        assert_eq!(cambia(&mut c.cuerpo), 1, "{t}");
        assert!(comparar(&p, BASE, &f, &c, 100).dif.is_some(), "{t}");
    }
}
