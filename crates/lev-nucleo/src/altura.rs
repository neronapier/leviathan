//! Cuántos bytes de argumentos retira de la pila cada llamada desconocida, en x86 de 32 bits.
//!
//! Con stdcall o thiscall los retira la función llamada; con cdecl, quien llama. Por un puntero no se sabe
//! cuál es, pero la pila tiene que cuadrar: en cada unión de caminos, al recuperar un registro guardado y al volver.
use crate::convenio::Instr;
use iced_x86::{Instruction, Mnemonic, OpKind, Register};
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;

/// Altura de la pila respecto a la entrada, donde está la dirección de retorno.
#[derive(Clone)]
struct Estado {
    /// `None` tras un ajuste que no es constante.
    esp: Option<i64>,
    ebp: Option<i64>,
    /// Bytes empujados que aún nadie ha retirado.
    pend: i64,
    /// Registro que guarda cada ranura.
    ranuras: BTreeMap<i64, Register>,
}
pub struct Codigo<'a> {
    pub dir: u64,
    pub instr: &'a BTreeMap<u64, Instr>,
    /// Instrucciones que pueden seguir a una; `None` entre ellas si el camino sale hacia otra función.
    pub sigue: &'a dyn Fn(u64) -> Vec<Option<u64>>,
    /// Bytes que retira una llamada, si se conoce la función; negativo si los añade.
    pub retira: &'a dyn Fn(u64) -> Option<i64>,
}
fn x86(i: &Instr) -> Option<&Instruction> {
    match i { Instr::X86(i) => Some(i), _ => None }
}
/// Constante que se suma a ESP con `add`, `sub` o `lea esp, [esp+k]`.
fn ajuste(i: &Instruction) -> Option<i64> {
    if i.op_count() != 2 || i.op0_kind() != OpKind::Register || i.op0_register() != Register::ESP {
        return None;
    }
    let k = || (i.op1_kind() != OpKind::Register && i.op1_kind() != OpKind::Memory).then(|| i.immediate(1) as i32 as i64);
    match i.mnemonic() {
        Mnemonic::Add => k(),
        Mnemonic::Sub => k().map(|k| -k),
        Mnemonic::Lea if i.memory_base() == Register::ESP && i.memory_index() == Register::None => Some(i.memory_displacement64() as i32 as i64),
        _ => None,
    }
}
impl Codigo<'_> {
    /// Lo primero que hace con la pila lo que va detrás de una llamada, si es enseguida.
    fn detras(&self, d: u64, n: usize) -> Option<i64> {
        for (_, i) in self.instr.range(d + 1..).take(n) {
            let i = x86(i)?;
            if let Some(k) = ajuste(i) {
                return Some(k);
            }
            match i.mnemonic() {
                Mnemonic::Pop if matches!(i.op0_register(), Register::ECX | Register::EDX) => return Some(4),
                Mnemonic::Push | Mnemonic::Pop | Mnemonic::Call | Mnemonic::Leave | Mnemonic::Ret => return None,
                _ if i.is_jcc_short_or_near() || i.is_jmp_short_or_near() || i.is_jmp_near_indirect() => return None,
                _ => {}
            }
        }
        None
    }
    /// Recorre la función con unos bytes retirados por llamada. Devuelve si todo cuadra y, para cada
    /// llamada desconocida, los bytes que tenía empujados.
    fn cuadra(&self, l: &FxHashMap<u64, i64>) -> (bool, BTreeMap<u64, i64>) {
        let mut visto: FxHashMap<u64, (Option<i64>, Option<i64>)> = FxHashMap::default();
        let mut pendientes = BTreeMap::new();
        let mut bien = true;
        let mut pend = vec![(self.dir, Estado { esp: Some(0), ebp: None, pend: 0, ranuras: BTreeMap::new() })];
        while let Some((d, mut e)) = pend.pop() {
            if let Some((sp, bp)) = visto.get(&d) {
                let choca = |a: Option<i64>, b: Option<i64>| a.zip(b).is_some_and(|(a, b)| a != b);
                bien &= !choca(*sp, e.esp) && !choca(*bp, e.ebp);
                continue;
            }
            visto.insert(d, (e.esp, e.ebp));
            let Some(i) = self.instr.get(&d).and_then(x86) else { continue };
            let reg0 = if i.op_count() > 0 && i.op0_kind() == OpKind::Register { i.op0_register() } else { Register::None };
            match i.mnemonic() {
                Mnemonic::Call => {
                    let n = (self.retira)(d).unwrap_or_else(|| {
                        pendientes.insert(d, e.pend);
                        l.get(&d).copied().unwrap_or(0)
                    });
                    e.esp = e.esp.map(|x| x + n);
                    e.pend = (e.pend - n).max(0);
                    // Una llamada a la instrucción siguiente deja su dirección en la pila.
                    if let (true, Some(x)) = (n < 0, e.esp) {
                        e.ranuras.insert(x, Register::None);
                    }
                }
                Mnemonic::Push => {
                    e.esp = e.esp.map(|x| x - 4);
                    e.pend += 4;
                    if let Some(x) = e.esp {
                        e.ranuras.insert(x, reg0);
                    }
                }
                Mnemonic::Pop => {
                    if let Some(x) = e.esp {
                        // `push 1; pop esi` carga una constante: solo se exige si lo empujado era otro registro.
                        if [Register::EBX, Register::ESI, Register::EDI, Register::EBP].contains(&reg0) {
                            bien &= e.ranuras.get(&x).is_some_and(|r| *r == reg0 || *r == Register::None);
                        }
                        e.esp = Some(x + 4);
                    }
                    if reg0 == Register::EBP {
                        e.ebp = None;
                    }
                    if reg0 == Register::ESP {
                        e.esp = None;
                    }
                    e.pend = (e.pend - 4).max(0);
                }
                Mnemonic::Leave => {
                    e.esp = e.ebp.map(|x| x + 4);
                    e.ebp = None;
                }
                Mnemonic::Ret => bien &= e.esp.is_none_or(|x| x == 0),
                Mnemonic::Mov if reg0 == Register::EBP => e.ebp = if i.op1_kind() == OpKind::Register && i.op1_register() == Register::ESP { e.esp } else { None },
                Mnemonic::Mov if reg0 == Register::ESP => {
                    e.esp = if i.op1_kind() == OpKind::Register && i.op1_register() == Register::EBP { e.ebp } else { None };
                    e.pend = 0;
                }
                // Alinear la pila no cambia las cuentas: se deshace con EBP.
                Mnemonic::And if reg0 == Register::ESP => {}
                Mnemonic::Lea if reg0 == Register::ESP && i.memory_base() == Register::EBP && i.memory_index() == Register::None => {
                    e.esp = e.ebp.map(|x| x + i.memory_displacement64() as i32 as i64);
                    e.pend = 0;
                }
                _ if reg0 == Register::ESP && !matches!(i.mnemonic(), Mnemonic::Cmp | Mnemonic::Test) => match ajuste(i) {
                    Some(k) => {
                        e.esp = e.esp.map(|x| x + k);
                        // Lo empujado antes de reservar sitio son registros guardados, no argumentos.
                        e.pend = if k > 0 { (e.pend - k).max(0) } else { 0 };
                    }
                    None => e.esp = None,
                },
                Mnemonic::Xchg if i.op1_kind() == OpKind::Register && i.op1_register() == Register::ESP => e.esp = None,
                _ if reg0 == Register::EBP && !matches!(i.mnemonic(), Mnemonic::Cmp | Mnemonic::Test) => e.ebp = None,
                _ => {}
            }
            for s in (self.sigue)(d) {
                match s {
                    Some(s) => pend.push((s, e.clone())),
                    // Al pasar a otra función la pila está como al entrar.
                    None => bien &= e.esp.is_none_or(|x| x == 0),
                }
            }
        }
        (bien, pendientes)
    }
}
/// Bytes que retira cada llamada desconocida (solo las que retiran algo) y si la pila cuadra con ellos.
pub fn retiradas(c: &Codigo) -> (FxHashMap<u64, i64>, bool) {
    let nada = FxHashMap::default();
    let (bien, p) = c.cuadra(&nada);
    if p.is_empty() {
        return (nada, true);
    }
    // Sin argumentos empujados, un `sub esp, n` detrás solo puede reponer lo que se retiró. Suele ir justo
    // detrás, pero el compilador puede intercalar otras instrucciones.
    let repone = |cerca: usize| -> FxHashMap<u64, i64> {
        p.iter().filter(|x| *x.1 == 0).filter_map(|(d, _)| Some((*d, -c.detras(*d, cerca).filter(|k| *k < 0)?))).collect()
    };
    let (junto, lejos) = (repone(1), repone(8));
    if lejos.is_empty() && bien {
        return (nada, true);
    }
    for l in [&junto, &lejos] {
        if !l.is_empty() && c.cuadra(l).0 {
            return (l.clone(), true);
        }
    }
    // Empujados y sin nadie que los retire después: los retira la función llamada.
    let mut l = lejos;
    for (d, _) in p.iter() {
        let (_, p) = c.cuadra(&l);
        if let Some(n) = p.get(d).filter(|n| **n > 0 && c.detras(*d, 12).is_none_or(|k| k < 0)) {
            l.insert(*d, *n);
        }
    }
    let (bien, p) = c.cuadra(&l);
    if bien {
        return (l, true);
    }
    // Una sola suposición equivocada: se prueba a cambiar cada llamada.
    for (d, n) in p.iter().take(64) {
        for k in (0..=(*n + l.get(d).copied().unwrap_or(0)).min(64)).step_by(4) {
            let mut otra = l.clone();
            if k == 0 { otra.remove(d); } else { otra.insert(*d, k); }
            if otra != l && c.cuadra(&otra).0 {
                return (otra, true);
            }
        }
    }
    (nada, false)
}

#[cfg(test)]
mod pruebas {
    use super::*;
    use iced_x86::code_asm::*;
    /// Analiza código sin saltos hacia fuera; toda llamada es desconocida. Da los bytes por orden de llamada.
    fn mira(f: impl Fn(&mut CodeAssembler)) -> (Vec<i64>, bool) {
        let mut a = CodeAssembler::new(32).unwrap();
        f(&mut a);
        let b = a.assemble(0x1000).unwrap();
        let instr: BTreeMap<u64, Instr> = iced_x86::Decoder::with_ip(32, &b, 0x1000, 0).into_iter().map(|i| (i.ip(), Instr::X86(i))).collect();
        let sigue = |d: u64| {
            let i = x86(&instr[&d]).unwrap();
            match i.flow_control() {
                iced_x86::FlowControl::Return => vec![],
                iced_x86::FlowControl::ConditionalBranch => vec![Some(i.next_ip()), Some(i.near_branch_target())],
                _ => vec![Some(i.next_ip())],
            }
        };
        let (l, bien) = retiradas(&Codigo { dir: 0x1000, instr: &instr, sigue: &sigue, retira: &|_| None });
        (instr.iter().filter(|x| x86(x.1).unwrap().mnemonic() == Mnemonic::Call).map(|x| l.get(x.0).copied().unwrap_or(0)).collect(), bien)
    }
    #[test]
    fn repuesta_con_sub() {
        // GCC reserva los argumentos de una vez y repone lo que se llevó la función.
        let r = mira(|a| {
            let mut bucle = a.create_label();
            a.push(ebx).unwrap();
            a.sub(esp, 24).unwrap();
            a.set_label(&mut bucle).unwrap();
            a.mov(dword_ptr(esp), ebx).unwrap();
            a.call(dword_ptr(0x4000)).unwrap();
            a.sub(esp, 12).unwrap();
            a.cmp(eax, 3).unwrap();
            a.je(bucle).unwrap();
            a.call(dword_ptr(0x4004)).unwrap();
            a.add(esp, 24).unwrap();
            a.pop(ebx).unwrap();
            a.ret().unwrap();
        });
        assert_eq!(r, (vec![12, 0], true));
    }
    #[test]
    fn repuesta_con_otra_instruccion_en_medio() {
        let r = mira(|a| {
            a.sub(esp, 28).unwrap();
            a.call(dword_ptr(0x4000)).unwrap();
            a.mov(dword_ptr(esp), eax).unwrap();
            a.call(dword_ptr(0x4004)).unwrap();
            a.sub(esp, 4).unwrap();
            a.mov(dword_ptr(esp), eax).unwrap();
            a.call(dword_ptr(0x4008)).unwrap();
            a.xor(eax, eax).unwrap();
            a.sub(esp, 4).unwrap();
            a.add(esp, 28).unwrap();
            a.ret().unwrap();
        });
        assert_eq!(r, (vec![0, 4, 4], true));
    }
    #[test]
    fn empujados_por_msvc() {
        // stdcall de 8 bytes, cdecl de 4 y stdcall de 4.
        let r = mira(|a| {
            a.push(esi).unwrap();
            a.push(1).unwrap();
            a.push(eax).unwrap();
            a.call(dword_ptr(0x4000)).unwrap();
            a.push(eax).unwrap();
            a.call(dword_ptr(0x4004)).unwrap();
            a.add(esp, 4).unwrap();
            a.push(eax).unwrap();
            a.call(eax).unwrap();
            a.pop(esi).unwrap();
            a.ret().unwrap();
        });
        assert_eq!(r, (vec![8, 0, 4], true));
    }
    #[test]
    fn cdecl_con_limpieza_aplazada() {
        let r = mira(|a| {
            a.push(eax).unwrap();
            a.call(dword_ptr(0x4000)).unwrap();
            a.push(eax).unwrap();
            a.call(dword_ptr(0x4004)).unwrap();
            a.add(esp, 8).unwrap();
            a.ret().unwrap();
        });
        assert_eq!(r, (vec![0, 0], true));
    }
    #[test]
    fn si_no_cuadra_lo_dice() {
        let r = mira(|a| {
            a.push(esi).unwrap();
            a.call(dword_ptr(0x4000)).unwrap();
            a.sub(esp, 100).unwrap();
            a.pop(edi).unwrap();
            a.ret().unwrap();
        });
        assert!(!r.1);
    }
}
