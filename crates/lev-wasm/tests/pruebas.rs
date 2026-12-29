//! 1. Ida y vuelta: el C recuperado, compilado con gcc, hace lo mismo que el módulo en wasmi.
//! 2. Módulos reales del equipo (solo se leen). 3. Entradas cortadas y mutadas.

use std::fmt::Write;
use std::path::PathBuf;
use std::process::Command;
use wasm_encoder::*;

struct Azar(u64);
impl Azar {
    fn n(&mut self, k: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D).rotate_left(23) % k
    }
}

fn carpeta(n: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("lev-wasm-{n}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

// ---------- Generador ----------

use ValType::*;
type I = Instruction<'static>;

struct Gen<'a> {
    a: &'a mut Azar,
    s: Vec<I>,
    /// Tipo que lleva el salto a cada etiqueta, de fuera adentro.
    etiquetas: Vec<Option<ValType>>,
    firmas: &'a [(u32, Option<ValType>)],
    ret: Option<ValType>,
    gas: i32,
}

const PARAMS: [ValType; 4] = [I32, I64, F32, F64];
// Locales: 0-3 parámetros; 4-7 y 8-11 del mismo orden de tipos.
const GAS: u32 = 0;
const LIMPIA32: u32 = 0;
const LIMPIA64: u32 = 1;

impl Gen<'_> {
    fn p(&mut self, i: I) {
        self.s.push(i);
    }
    fn tipo(&mut self) -> ValType {
        [I32, I32, I32, I64, I64, F32, F64][self.a.n(7) as usize]
    }
    fn local(&mut self, t: ValType) -> u32 {
        PARAMS.iter().position(|x| *x == t).unwrap() as u32 + 4 * self.a.n(3) as u32
    }
    fn global(t: ValType) -> u32 {
        1 + PARAMS.iter().position(|x| *x == t).unwrap() as u32
    }
    fn mem(&mut self) -> MemArg {
        MemArg { offset: [0, 4, 100, 300, 60000, 7, 9, 64000][self.a.n(8) as usize], align: 0, target: MemArgTarget::Memory(0), ordering: None }
    }
    fn dir(&mut self, h: u32) {
        self.ex(I32, h);
        if self.a.n(40) != 0 {
            self.p(I::I32Const(0x3ff));
            self.p(I::I32And);
        }
    }
    fn cte(&mut self, t: ValType) {
        let k = self.a.n(9);
        let r = self.a.n(u64::MAX);
        let i = match k {
            0 => 0,
            1 => 1,
            2 => -1,
            3 => i64::MIN,
            4 => i32::MIN as i64,
            5 => r as i64,
            _ => (r % 40) as i64 - 8,
        };
        self.p(match t {
            I32 => I::I32Const(i as i32),
            I64 => I::I64Const(i),
            F32 => I::F32Const((if k == 3 { f32::INFINITY } else { i as f32 / 4.0 }).into()),
            _ => I::F64Const((if k == 3 { -0.0 } else { i as f64 / 8.0 }).into()),
        });
    }
    fn limpio(&mut self, t: ValType, h: u32) {
        self.ex(t, h);
        match t {
            F32 => self.p(I::Call(LIMPIA32)),
            F64 => self.p(I::Call(LIMPIA64)),
            _ => {}
        }
    }

    /// Deja en la pila un valor de tipo `t`.
    fn ex(&mut self, t: ValType, h: u32) {
        if h == 0 || self.gas <= 0 || self.a.n(6) == 0 {
            if self.a.n(3) == 0 { self.cte(t) } else {
                let l = self.local(t);
                self.p(I::LocalGet(l));
            }
            return;
        }
        self.gas -= 1;
        let h = h - 1;
        match self.a.n(20) {
            0 => {
                self.ex(t, h);
                let l = self.local(t);
                self.p(I::LocalTee(l));
            }
            1 => self.p(I::GlobalGet(Self::global(t))),
            2 => {
                self.dir(h);
                let m = self.mem();
                let v: &[I] = match t {
                    I32 => &[I::I32Load(m), I::I32Load8S(m), I::I32Load8U(m), I::I32Load16S(m), I::I32Load16U(m)],
                    I64 => &[I::I64Load(m), I::I64Load8S(m), I::I64Load8U(m), I::I64Load16S(m), I::I64Load16U(m), I::I64Load32S(m), I::I64Load32U(m)],
                    F32 => &[I::F32Load(m)],
                    _ => &[I::F64Load(m)],
                };
                let i = v[self.a.n(v.len() as u64) as usize].clone();
                self.p(i);
                match t {
                    F32 => self.p(I::Call(LIMPIA32)),
                    F64 => self.p(I::Call(LIMPIA64)),
                    _ => {}
                }
            }
            3 | 4 if self.firmas.iter().any(|f| f.1 == Some(t)) => {
                let v: Vec<u32> = self.firmas.iter().filter(|f| f.1 == Some(t)).map(|f| f.0).collect();
                let f = v[self.a.n(v.len() as u64) as usize];
                PARAMS.iter().for_each(|t| self.ex(*t, h.min(1)));
                self.p(I::Call(f));
            }
            5 => {
                self.ex(t, h);
                self.ex(t, h);
                self.ex(I32, h);
                self.p(I::Select);
            }
            6 => {
                self.ex(I32, h);
                self.p(I::If(BlockType::Result(t)));
                self.dentro(Some(t), h);
                self.p(I::Else);
                self.dentro(Some(t), h);
                self.p(I::End);
            }
            7 => {
                self.p(I::Block(BlockType::Result(t)));
                self.dentro(Some(t), h);
                self.p(I::End);
            }
            8 => {
                self.p(I::Loop(BlockType::Result(t)));
                self.etiquetas.push(None);
                self.gasto();
                self.lista(1, h);
                self.ex(t, h);
                self.etiquetas.pop();
                self.p(I::End);
            }
            _ => self.opera(t, h),
        }
    }

    fn dentro(&mut self, t: Option<ValType>, h: u32) {
        self.etiquetas.push(t);
        let n = self.a.n(3);
        self.lista(n, h);
        if let Some(t) = t {
            self.ex(t, h);
            if self.a.n(3) == 0 {
                self.ex(I32, h);
                self.p(I::BrIf(0));
            }
        }
        self.etiquetas.pop();
    }

    fn opera(&mut self, t: ValType, h: u32) {
        let k = self.a.n(30) as usize;
        let uno = |g: &mut Self, de: ValType, i: I| {
            g.ex(de, h);
            g.p(i);
        };
        match t {
            I32 => {
                let c32 = [I::I32Eq, I::I32Ne, I::I32LtS, I::I32LtU, I::I32GtS, I::I32GtU, I::I32LeS, I::I32LeU, I::I32GeS, I::I32GeU];
                let c64 = [I::I64Eq, I::I64Ne, I::I64LtS, I::I64LtU, I::I64GtS, I::I64GtU, I::I64LeS, I::I64LeU, I::I64GeS, I::I64GeU];
                let f = [I::F32Eq, I::F32Ne, I::F32Lt, I::F32Gt, I::F32Le, I::F32Ge];
                let d = [I::F64Eq, I::F64Ne, I::F64Lt, I::F64Gt, I::F64Le, I::F64Ge];
                let b = [I::I32Add, I::I32Sub, I::I32Mul, I::I32And, I::I32Or, I::I32Xor, I::I32Shl, I::I32ShrS, I::I32ShrU, I::I32Rotl, I::I32Rotr, I::I32DivS, I::I32DivU, I::I32RemS, I::I32RemU];
                match k {
                    0..=3 => self.dos(I32, h, &c32),
                    4 | 5 => self.dos(I64, h, &c64),
                    6 => self.dos(F32, h, &f),
                    7 => self.dos(F64, h, &d),
                    8 | 9 => uno(self, I32, I::I32Eqz),
                    10 => uno(self, I64, I::I64Eqz),
                    11 => uno(self, I64, I::I32WrapI64),
                    12 => uno(self, I32, I::I32Clz),
                    13 => uno(self, I32, I::I32Ctz),
                    14 => uno(self, I32, I::I32Popcnt),
                    15 => uno(self, I32, I::I32Extend8S),
                    16 => uno(self, I32, I::I32Extend16S),
                    17 => { let i = if self.a.n(8) != 0 { I::I32TruncSatF32S } else { I::I32TruncF32S }; uno(self, F32, i) },
                    18 => { let i = if self.a.n(8) != 0 { I::I32TruncSatF64U } else { I::I32TruncF64U }; uno(self, F64, i) },
                    19 => {
                        self.limpio(F32, h);
                        self.p(I::I32ReinterpretF32);
                    }
                    _ => self.dos(I32, h, &b),
                }
            }
            I64 => {
                let b = [I::I64Add, I::I64Sub, I::I64Mul, I::I64And, I::I64Or, I::I64Xor, I::I64Shl, I::I64ShrS, I::I64ShrU, I::I64Rotl, I::I64Rotr, I::I64DivS, I::I64DivU, I::I64RemS, I::I64RemU];
                match k {
                    0..=4 => uno(self, I32, I::I64ExtendI32S),
                    5..=9 => uno(self, I32, I::I64ExtendI32U),
                    10 => uno(self, I64, I::I64Clz),
                    11 => uno(self, I64, I::I64Ctz),
                    12 => uno(self, I64, I::I64Popcnt),
                    13 => uno(self, I64, I::I64Extend8S),
                    14 => uno(self, I64, I::I64Extend16S),
                    15 => uno(self, I64, I::I64Extend32S),
                    16 => uno(self, F32, I::I64TruncSatF32U),
                    17 => { let i = if self.a.n(8) != 0 { I::I64TruncSatF64S } else { I::I64TruncF64S }; uno(self, F64, i) },
                    18 => {
                        self.limpio(F64, h);
                        self.p(I::I64ReinterpretF64);
                    }
                    _ => self.dos(I64, h, &b),
                }
            }
            F32 => match k {
                0 => uno(self, I32, I::F32ConvertI32S),
                1 => uno(self, I32, I::F32ConvertI32U),
                2 => uno(self, I64, I::F32ConvertI64S),
                3 => uno(self, I64, I::F32ConvertI64U),
                4 => uno(self, F64, I::F32DemoteF64),
                5 => uno(self, F32, I::F32Neg),
                6 => uno(self, F32, I::F32Abs),
                7 => uno(self, F32, I::F32Sqrt),
                8 => uno(self, F32, I::F32Nearest),
                9 => uno(self, F32, I::F32Floor),
                10 => {
                    self.ex(F32, h);
                    self.limpio(F32, h);
                    self.p(I::F32Copysign);
                }
                _ => self.dos(F32, h, &[I::F32Add, I::F32Sub, I::F32Mul, I::F32Div, I::F32Min, I::F32Max]),
            },
            _ => match k {
                0 => uno(self, I32, I::F64ConvertI32S),
                1 => uno(self, I32, I::F64ConvertI32U),
                2 => uno(self, I64, I::F64ConvertI64S),
                3 => uno(self, I64, I::F64ConvertI64U),
                4 => uno(self, F32, I::F64PromoteF32),
                5 => uno(self, F64, I::F64Neg),
                6 => uno(self, F64, I::F64Abs),
                7 => uno(self, F64, I::F64Ceil),
                8 => uno(self, F64, I::F64Trunc),
                9 => uno(self, F64, I::F64Nearest),
                _ => self.dos(F64, h, &[I::F64Add, I::F64Sub, I::F64Mul, I::F64Div, I::F64Min, I::F64Max]),
            },
        }
    }

    fn dos(&mut self, t: ValType, h: u32, v: &[I]) {
        self.ex(t, h);
        self.ex(t, h);
        let i = v[self.a.n(v.len() as u64) as usize].clone();
        // Que casi ninguna división falle: divisor impar y no negativo.
        if self.a.n(10) != 0 {
            match i {
                I::I32DivS | I::I32DivU | I::I32RemS | I::I32RemU => [I::I32Const(0xfff), I::I32And, I::I32Const(1), I::I32Or].into_iter().for_each(|i| self.p(i)),
                I::I64DivS | I::I64DivU | I::I64RemS | I::I64RemU => [I::I64Const(0xfff), I::I64And, I::I64Const(1), I::I64Or].into_iter().for_each(|i| self.p(i)),
                _ => {}
            }
        }
        self.p(i);
    }

    /// Cada vuelta de un bucle consume gas; al acabarse, la función termina.
    fn gasto(&mut self) {
        self.p(I::GlobalGet(GAS));
        self.p(I::I32Const(1));
        self.p(I::I32Sub);
        self.p(I::GlobalSet(GAS));
        self.p(I::GlobalGet(GAS));
        self.p(I::I32Const(0));
        self.p(I::I32LtS);
        self.p(I::If(BlockType::Empty));
        self.etiquetas.push(None);
        self.vuelve();
        self.etiquetas.pop();
        self.p(I::End);
    }

    fn vuelve(&mut self) {
        if let Some(t) = self.ret {
            // Sin llamadas: sin gas, la salida debe ser inmediata.
            self.ex(t, 0);
        }
        self.p(I::Return);
    }

    /// Salto incondicional a una etiqueta cualquiera.
    fn salta(&mut self, h: u32) {
        let k = self.a.n(self.etiquetas.len() as u64) as usize;
        if let Some(t) = self.etiquetas[self.etiquetas.len() - 1 - k] {
            self.ex(t, h);
        }
        self.p(I::Br(k as u32));
    }

    fn lista(&mut self, n: u64, h: u32) {
        for _ in 0..n {
            self.sent(h);
        }
    }

    fn sent(&mut self, h: u32) {
        if self.gas <= 0 {
            return;
        }
        self.gas -= 1;
        let h = h.saturating_sub(1);
        let t = self.tipo();
        match self.a.n(16) {
            0..=3 => {
                self.ex(t, h.max(2));
                let l = self.local(t);
                self.p(I::LocalSet(l));
            }
            4 => {
                self.ex(t, h);
                self.p(I::GlobalSet(Self::global(t)));
            }
            5 | 6 => {
                self.dir(h);
                self.limpio(t, h.max(1));
                let m = self.mem();
                let v: &[I] = match t {
                    I32 => &[I::I32Store(m), I::I32Store8(m), I::I32Store16(m)],
                    I64 => &[I::I64Store(m), I::I64Store8(m), I::I64Store16(m), I::I64Store32(m)],
                    F32 => &[I::F32Store(m)],
                    _ => &[I::F64Store(m)],
                };
                let i = v[self.a.n(v.len() as u64) as usize].clone();
                self.p(i);
            }
            7 | 8 => {
                self.ex(I32, h.max(1));
                self.p(I::If(BlockType::Empty));
                self.dentro(None, h);
                if self.a.n(3) == 0 {
                    self.etiquetas.push(None);
                    self.salta(h);
                    self.etiquetas.pop();
                }
                if self.a.n(2) == 0 {
                    self.p(I::Else);
                    self.dentro(None, h);
                }
                self.p(I::End);
            }
            9 | 10 => {
                let n = 1 + self.a.n(3);
                for _ in 0..n {
                    self.p(I::Block(BlockType::Empty));
                    self.etiquetas.push(None);
                }
                for _ in 0..n {
                    self.lista(2, h);
                    self.salto_cond(h);
                    self.etiquetas.pop();
                    self.p(I::End);
                }
            }
            11 | 12 => {
                self.p(I::Loop(BlockType::Empty));
                self.etiquetas.push(None);
                self.gasto();
                let k = 1 + self.a.n(3);
                self.lista(k, h);
                self.salto_cond(h);
                self.etiquetas.pop();
                self.p(I::End);
            }
            13 => {
                // Conmutador con casos que caen unos en otros.
                let n = 2 + self.a.n(4) as u32;
                for _ in 0..n {
                    self.p(I::Block(BlockType::Empty));
                    self.etiquetas.push(None);
                }
                self.ex(I32, h.max(1));
                if self.a.n(2) == 0 {
                    self.p(I::I32Const(7));
                    self.p(I::I32And);
                }
                let v: Vec<u32> = (0..self.a.n(7)).map(|_| self.a.n(n as u64) as u32).collect();
                let d = self.a.n(n as u64) as u32;
                self.p(I::BrTable(v.into(), d));
                for i in 0..n {
                    self.etiquetas.pop();
                    self.p(I::End);
                    if i + 1 < n {
                        self.lista(1, h);
                        if self.a.n(3) != 0 {
                            self.p(I::Br(n - 2 - i));
                        }
                    }
                }
            }
            14 => {
                self.ex(t, h);
                self.p(I::Drop);
            }
            _ => {
                let v: Vec<u32> = self.firmas.iter().filter(|f| f.1.is_none()).map(|f| f.0).collect();
                if !v.is_empty() {
                    PARAMS.iter().for_each(|t| self.ex(*t, h));
                    let f = v[self.a.n(v.len() as u64) as usize];
                    self.p(I::Call(f));
                }
            }
        }
    }

    fn salto_cond(&mut self, h: u32) {
        let v: Vec<u32> = (0..self.etiquetas.len()).filter(|k| self.etiquetas[self.etiquetas.len() - 1 - k].is_none()).map(|k| k as u32).collect();
        if !v.is_empty() {
            self.ex(I32, h.max(1));
            let k = v[self.a.n(v.len().min(4) as u64) as usize];
            self.p(I::BrIf(k));
        }
    }
}

const POR_MODULO: usize = 12;

/// Módulo aleatorio y tipo de resultado de cada función exportada `e0`, `e1`…
fn genera(a: &mut Azar) -> (Vec<u8>, Vec<Option<ValType>>) {
    let mut tipos = TypeSection::new();
    tipos.ty().function([F32], [F32]);
    tipos.ty().function([F64], [F64]);
    let res = [None, Some(I32), Some(I64), Some(F32), Some(F64)];
    res.iter().for_each(|r| tipos.ty().function(PARAMS, *r));
    let mut fs = FunctionSection::new();
    let mut cod = CodeSection::new();
    fs.function(0);
    fs.function(1);
    let mut f = Function::new([]);
    [I::LocalGet(0), I::F32Const(1.0f32.into()), I::LocalGet(0), I::LocalGet(0), I::F32Eq, I::Select, I::End].iter().for_each(|i| {
        f.instruction(i);
    });
    cod.function(&f);
    let mut f = Function::new([]);
    [I::LocalGet(0), I::F64Const(1.0f64.into()), I::LocalGet(0), I::LocalGet(0), I::F64Eq, I::Select, I::End].iter().for_each(|i| {
        f.instruction(i);
    });
    cod.function(&f);
    let mut firmas = vec![];
    let mut exp = ExportSection::new();
    for i in 0..POR_MODULO {
        let k = a.n(5) as usize;
        fs.function(2 + k as u32);
        let gas = 20 + a.n(130) as i32;
        let mut g = Gen { a, s: vec![], etiquetas: vec![res[k]], firmas: &firmas, ret: res[k], gas };
        // También cada llamada gasta: así el trabajo total está acotado.
        g.gasto();
        while g.gas > 5 {
            g.sent(5);
        }
        g.gas = 5;
        g.vuelve();
        let s = std::mem::take(&mut g.s);
        let mut f = Function::new([(1, I32), (1, I64), (1, F32), (1, F64), (1, I32), (1, I64), (1, F32), (1, F64)]);
        s.iter().for_each(|i| {
            f.instruction(i);
        });
        f.instruction(&I::End);
        cod.function(&f);
        firmas.push((2 + i as u32, res[k]));
    }
    let mut rs = vec![];
    for (i, (f, r)) in firmas.iter().enumerate() {
        fs.function(2 + res.iter().position(|x| x == r).unwrap() as u32);
        let mut e = Function::new([]);
        [I::I32Const(300), I::GlobalSet(GAS), I::LocalGet(0), I::LocalGet(1), I::LocalGet(2), I::LocalGet(3), I::Call(*f), I::End].iter().for_each(|i| {
            e.instruction(i);
        });
        cod.function(&e);
        exp.export(&format!("e{i}"), ExportKind::Func, (2 + POR_MODULO + i) as u32);
        rs.push(*r);
    }
    exp.export("mem", ExportKind::Memory, 0);
    let mut gl = GlobalSection::new();
    let g = |t| GlobalType { val_type: t, mutable: true, shared: false };
    gl.global(g(I32), &ConstExpr::i32_const(0));
    gl.global(g(I32), &ConstExpr::i32_const(5));
    gl.global(g(I64), &ConstExpr::i64_const(-9));
    gl.global(g(F32), &ConstExpr::f32_const(2.5.into()));
    gl.global(g(F64), &ConstExpr::f64_const((-0.5).into()));
    for (i, n) in ["ga", "gb", "gc", "gd"].iter().enumerate() {
        exp.export(n, ExportKind::Global, i as u32 + 1);
    }
    let mut mem = MemorySection::new();
    mem.memory(MemoryType { minimum: 1, maximum: Some(1), memory64: false, shared: false, page_size_log2: None });
    let mut m = Module::new();
    m.section(&tipos).section(&fs).section(&mem).section(&gl).section(&exp).section(&cod);
    (m.finish(), rs)
}

// ---------- Ejecución ----------

const ENTRADAS: [(i32, i64, f32, f64); 5] = [(0, 0, 0.0, 0.0), (1, -1, 1.5, -2.25), (-7, 1 << 40, -3.0, 1e10), (i32::MIN, i64::MIN, 1e20, 0.1), (1000, 77, 0.25, 1e300)];

fn fnv(b: &[u8]) -> u64 {
    b.iter().fold(0xcbf2_9ce4_8422_2325, |h, c| (h ^ *c as u64).wrapping_mul(0x0100_0000_01b3))
}

fn en_wasmi(b: &[u8], rs: &[Option<ValType>]) -> String {
    use wasmi::*;
    let e = Engine::default();
    let m = Module::new(&e, b).expect("el generador produce módulos válidos");
    let mut s = Store::new(&e, ());
    let i = Linker::new(&e).instantiate_and_start(&mut s, &m).unwrap();
    let mem = i.get_memory(&s, "mem").unwrap();
    let mut o = String::new();
    let ver = |v: &Val| match v {
        Val::I32(x) => format!("{:x}", *x as u32),
        Val::I64(x) => format!("{x:x}"),
        Val::F32(x) => if x.to_float().is_nan() { "nan".into() } else { format!("{:x}", x.to_bits()) },
        Val::F64(x) => if x.to_float().is_nan() { "nan".into() } else { format!("{:x}", x.to_bits()) },
        _ => "?".into(),
    };
    for (k, r) in rs.iter().enumerate() {
        let f = i.get_func(&s, &format!("e{k}")).unwrap();
        for (j, x) in ENTRADAS.iter().enumerate() {
            let mut sal = vec![Val::I32(0); r.is_some() as usize];
            let q = f.call(&mut s, &[Val::I32(x.0), Val::I64(x.1), Val::F32(x.2.into()), Val::F64(x.3.into())], &mut sal);
            let t = match q {
                Err(_) => "trampa".into(),
                Ok(()) => sal.first().map_or("-".into(), &ver),
            };
            let g: Vec<String> = ["ga", "gb", "gc", "gd"].iter().map(|n| ver(&i.get_global(&s, n).unwrap().get(&s))).collect();
            let _ = writeln!(o, "e{k} {j} {t} {} {:x}", g.join(" "), fnv(mem.data(&s)));
        }
    }
    o
}

fn en_c(b: &[u8], rs: &[Option<ValType>], d: &std::path::Path) -> (String, lev_wasm::Recuento) {
    en_c_con(b, rs, d, |_| vec![])
}
/// `cambia` da los nombres nuevos: (el de antes, el de ahora).
fn en_c_con(b: &[u8], rs: &[Option<ValType>], d: &std::path::Path, cambia: impl Fn(&mut lev_comun::Salida) -> Vec<(String, String)>) -> (String, lev_wasm::Recuento) {
    let (mut s, k) = lev_wasm::decompilar_con_recuento(b).unwrap();
    let nuevos: String = cambia(&mut s).iter().map(|(a, b)| format!("#define {a} {b}\n")).collect();
    std::fs::create_dir_all(d).unwrap();
    for a in &s.archivos {
        std::fs::write(d.join(&a.ruta), &a.texto).unwrap();
    }
    let mut c = String::from(
        "#include <setjmp.h>\n#include <stdio.h>\n#include <inttypes.h>\nstatic jmp_buf salto;\n#define trampa() longjmp(salto, 1)\n#include \"modulo.c\"\n/* nombres */\n\
         static void v_i32(int32_t x) { printf(\"%\" PRIx32, (uint32_t)x); }\nstatic void v_i64(int64_t x) { printf(\"%\" PRIx64, (uint64_t)x); }\n\
         static void v_f32(float x) { if (x != x) printf(\"nan\"); else v_i32(w_bits_f32(x)); }\nstatic void v_f64(double x) { if (x != x) printf(\"nan\"); else v_i64(w_bits_f64(x)); }\n\
         static void estado(void) { uint64_t h = 0xcbf29ce484222325u; for (uint64_t i = 0; i < memoria_tam; i++) h = (h ^ memoria[i]) * 0x100000001b3u;\n\
         printf(\" \"); v_i32(ga); printf(\" \"); v_i64(gb); printf(\" \"); v_f32(gc); printf(\" \"); v_f64(gd); printf(\" %\" PRIx64 \"\\n\", h); }\n\
         int principal(void) { inicia();\n",
    );
    c = c.replace("/* nombres */\n", &nuevos);
    for (k, r) in rs.iter().enumerate() {
        for (j, x) in ENTRADAS.iter().enumerate() {
            let ll = format!("e{k}(INT32_C({}) , w_bits_f64(w_f64_bits(0x{:x})), w_f32_bits(0x{:x}), w_f64_bits(0x{:x}))", if x.0 == i32::MIN { "-2147483647 - 1".into() } else { x.0.to_string() }, x.1, x.2.to_bits(), x.3.to_bits());
            let ll = ll.replace("INT32_C(-2147483647 - 1)", "INT32_MIN");
            let v = match r {
                None => format!("{ll}; printf(\"-\");"),
                Some(I32) => format!("v_i32({ll});"),
                Some(I64) => format!("v_i64({ll});"),
                Some(F32) => format!("v_f32({ll});"),
                _ => format!("v_f64({ll});"),
            };
            let _ = writeln!(c, "printf(\"e{k} {j} \"); if (setjmp(salto)) printf(\"trampa\"); else {{ {v} }} estado();");
        }
    }
    c.push_str("return 0; }\n#undef main\nint main(void) { return principal(); }\n");
    std::fs::write(d.join("prueba.c"), c).unwrap();
    (compila_y_ejecuta(d), k)
}

fn compila_y_ejecuta(d: &std::path::Path) -> String {
    let r = Command::new("gcc").args(["-std=c11", "-w", "-O1", "-fwrapv", "-fno-strict-aliasing", "-ffp-contract=off", "-frounding-math", "-o"]).arg(d.join("prueba")).arg(d.join("prueba.c")).arg("-lm").output().unwrap();
    assert!(r.status.success(), "gcc no acepta {}:\n{}", d.display(), String::from_utf8_lossy(&r.stderr).chars().take(3000).collect::<String>());
    let r = Command::new("timeout").arg("20").arg(d.join("prueba")).output().unwrap();
    String::from_utf8_lossy(&r.stdout).into_owned()
}

/// Con todos los nombres cambiados, el programa hace lo mismo.
#[test]
fn todos_los_nombres_cambiados() {
    use lev_comun::grafo::{escrito::variables, Clase};
    let d = carpeta("nombres");
    for i in 0..12u64 {
        let (b, rs) = genera(&mut Azar((i + 7001).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1));
        let (sal, _) = en_c_con(&b, &rs, &d.join(i.to_string()), |s| {
            let n = s.grafo.nodos().to_vec();
            let mut p: lev_comun::Pedidos = n.iter().enumerate().filter(|x| matches!(x.1.clase, Clase::Funcion | Clase::Dato)).map(|(k, x)| (x.id.clone(), format!("zg{k}"))).collect();
            let a = s.archivos.iter().find(|a| a.ruta == "modulo.c").unwrap();
            p.extend(variables(&a.ruta, &a.texto, n.iter()).into_iter().enumerate().map(|(k, x)| (x.id, format!("zl{k}"))));
            assert!(p.keys().any(|k| k.starts_with("v@")) && p.len() > 6, "{p:?}");
            let no = s.renombrar(&p);
            assert_eq!(no, vec![]);
            n.iter().filter(|x| matches!(x.clase, Clase::Funcion | Clase::Dato) && !x.nombre.starts_with("memoria_")).filter_map(|x| Some((x.nombre.clone(), p.get(&x.id)?.clone()))).collect()
        });
        assert_eq!(sal, en_wasmi(&b, &rs), "{i}");
    }
}
#[test]
fn lo_que_no_se_puede_cambiar() {
    let b = wat::parse_str(include_str!("programas/variado.wat")).unwrap();
    let s = lev_wasm::decompilar(&b).unwrap();
    let id = |n: &str| s.grafo.nodos().iter().find(|x| x.nombre == n).unwrap_or_else(|| panic!("{n}")).id.clone();
    let m = s.grafo.nodos().iter().find(|x| x.id.starts_with("m@")).unwrap().id.clone();
    for (i, n, dice) in [(id("suma"), "resta", "ya hay otro"), (id("suma"), "int", "no sirve"), (id("suma"), "memcpy", "cabecera"), (id("env.avisa"), "avisar", "es de fuera"), (m, "otro", "no tiene clases ni campos")] {
        let mut r = s.clone();
        let no = r.renombrar(&[(i.clone(), n.to_string())].into());
        assert!(no.len() == 1 && no[0].1.contains(dice), "{i} {n}: {no:?}");
        assert_eq!(r.archivos, s.archivos);
    }
}

#[test]
fn modulos_aleatorios_hacen_lo_mismo() {
    let d = carpeta("azar");
    let n: u64 = std::env::var("LEV_MODULOS").ok().and_then(|x| x.parse().ok()).unwrap_or(120);
    let base: u64 = std::env::var("LEV_SEMILLA").ok().and_then(|x| x.parse().ok()).unwrap_or(1);
    let sig = std::sync::atomic::AtomicU64::new(0);
    let malos = std::sync::Mutex::new(vec![]);
    let suma = std::sync::Mutex::new((0, 0, 0, 0));
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| loop {
                let i = sig.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= n {
                    break;
                }
                let (b, rs) = genera(&mut Azar((base + i).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1));
                let c = d.join(i.to_string());
                let (sal, k) = en_c(&b, &rs, &c);
                let bien = en_wasmi(&b, &rs);
                {
                    let mut t = suma.lock().unwrap();
                    t.0 += k.recuperadas;
                    t.1 += k.fallidas;
                    t.2 += bien.lines().count();
                    t.3 += bien.matches("trampa").count();
                }
                if sal == bien {
                    let _ = std::fs::remove_dir_all(&c);
                } else {
                    std::fs::write(c.join("m.wasm"), &b).unwrap();
                    let l = bien.lines().zip(sal.lines()).find(|(a, b)| a != b);
                    malos.lock().unwrap().push(format!("{}: {l:?}", c.display()));
                }
            });
        }
    });
    let malos = malos.into_inner().unwrap();
    let t = suma.into_inner().unwrap();
    println!("{n} módulos, {} funciones ({} sin traducir), {} llamadas comparadas ({} con trampa), {} módulos distintos", t.0, t.1, t.2, t.3, malos.len());
    assert!(malos.is_empty() && t.1 == 0, "{}", malos.join("\n"));
    let _ = std::fs::remove_dir_all(d);
}

#[test]
fn programa_propio() {
    let b = wat::parse_str(include_str!("programas/variado.wat")).unwrap();
    let (s, k) = lev_wasm::decompilar_con_recuento(&b).unwrap();
    assert_eq!((k.fallidas, k.saltos, &s.notas[..]), (0, 0, &[][..]));
    let c = &s.archivos[0].texto;
    for x in ["while (", "switch (", "int32_t longitud(int32_t s)", "\"hola, mundo\"", "importadas. */", "default:", "exportada como «factorial»", "sigue en el caso siguiente"] {
        assert!(c.contains(x), "falta {x}:\n{c}");
    }
    let d = carpeta("propio");
    for a in &s.archivos {
        std::fs::write(d.join(&a.ruta), &a.texto).unwrap();
    }
    let casos: Vec<(&str, i64)> = [("texto", 0), ("aplica", 0), ("aplica", 1), ("aplica", 2), ("doble", -5), ("bloques", 20), ("bloques", 3), ("factorial", 0), ("factorial", 20), ("collatz", 27), ("collatz", 1)]
        .into_iter()
        .chain((-1..7).map(|i| ("elige", i)))
        .collect();
    let mut p = format!("#include <stdio.h>\n#include \"{}\"\nvoid env_avisa(int32_t a, int64_t b) {{ printf(\"avisa %d %lld\\n\", a, (long long)b); }}\nvoid avisa(int32_t a, int64_t b) {{ env_avisa(a, b); }}\nint main_(void) {{ inicia();\n", s.archivos[0].ruta);
    // wasmi es la referencia.
    use wasmi::*;
    let e = Engine::default();
    let m = Module::new(&e, &b[..]).unwrap();
    let mut st = Store::new(&e, String::new());
    let mut l = Linker::new(&e);
    l.func_wrap("env", "avisa", |mut c: Caller<'_, String>, a: i32, b: i64| {
        let _ = writeln!(c.data_mut(), "avisa {a} {b}");
    })
    .unwrap();
    let i = l.instantiate_and_start(&mut st, &m).unwrap();
    for (f, x) in casos {
        let nombre = m.exports().find(|e| e.name() == f).map(|_| f).unwrap();
        let en_codigo = c.lines().skip_while(|l| !l.contains(&format!("exportada como «{nombre}»"))).nth(1).unwrap();
        let en_codigo = en_codigo.split('(').next().unwrap().split(' ').next_back().unwrap();
        let _ = writeln!(p, "printf(\"{f} %lld\\n\", (long long){en_codigo}({x}));");
        let g = i.get_func(&st, f).unwrap();
        let ent = if g.ty(&st).params()[0] == wasmi::ValType::I64 { Val::I64(x) } else { Val::I32(x as i32) };
        let mut r = [Val::I32(0)];
        g.call(&mut st, &[ent], &mut r).unwrap();
        let v = match r[0] {
            Val::I32(x) => x as i64,
            Val::I64(x) => x,
            _ => 0,
        };
        let _ = writeln!(st.data_mut(), "{f} {v}");
    }
    p.push_str("return 0; }\n#undef main\nint main(void) { return main_(); }\n");
    std::fs::write(d.join("prueba.c"), p).unwrap();
    assert_eq!(compila_y_ejecuta(&d), *st.data());
    let _ = std::fs::remove_dir_all(d);
}

#[test]
fn salida_determinista() {
    let (b, _) = genera(&mut Azar(99));
    let a = lev_wasm::decompilar(&b).unwrap();
    (0..5).for_each(|_| assert_eq!(a, lev_wasm::decompilar(&b).unwrap()));
}

#[test]
fn entradas_truncadas_y_mutadas() {
    let mut a = Azar(7);
    let mut bases = vec![wat::parse_str(include_str!("programas/variado.wat")).unwrap()];
    bases.extend((0..3).map(|_| genera(&mut a).0));
    let (mut n, mut leidas, mut peor) = (0, 0, 0);
    let mut prueba = |b: &[u8]| {
        let t = std::time::Instant::now();
        n += 1;
        let r = std::panic::catch_unwind(|| lev_wasm::decompilar(b).is_ok());
        if r.is_err() {
            std::fs::write(std::env::temp_dir().join("lev-wasm-panico.wasm"), b).unwrap();
        }
        leidas += r.unwrap() as u32;
        peor = peor.max(t.elapsed().as_millis());
    };
    for b in &bases {
        for i in 0..300 {
            prueba(&b[..b.len() * i / 300]);
        }
        for _ in 0..std::env::var("LEV_MUTADAS").ok().and_then(|x| x.parse().ok()).unwrap_or(1200) {
            let mut c = b.clone();
            for _ in 0..1 + a.n(4) {
                let i = a.n(c.len() as u64) as usize;
                c[i] = if a.n(2) == 0 { a.n(256) as u8 } else { c[i] ^ (1 << a.n(8)) };
            }
            prueba(&c);
        }
    }
    // Anidamiento extremo.
    for hondo in [2_000usize, 11_000, 200_000] {
        let mut f = Function::new([]);
        (0..hondo).for_each(|_| {
            f.instruction(&I::Block(BlockType::Empty));
        });
        (0..hondo).for_each(|i| {
            f.instruction(&I::LocalGet(0)).instruction(&I::BrIf((hondo - 1 - i).min(i) as u32 % (hondo - i) as u32)).instruction(&I::End);
        });
        f.instruction(&I::End);
        let (mut t, mut s, mut c) = (TypeSection::new(), FunctionSection::new(), CodeSection::new());
        t.ty().function([I32], []);
        s.function(0);
        c.function(&f);
        let mut m = Module::new();
        m.section(&t).section(&s).section(&c);
        prueba(&m.finish());
    }
    println!("{n} entradas dañadas, {leidas} todavía legibles, la más lenta {peor} ms");
}

/// Módulos de otros que haya en el equipo: `LEV_CORPUS` es un archivo con una ruta por línea.
#[test]
fn modulos_reales() {
    let Some(l) = std::env::var_os("LEV_CORPUS") else {
        println!("sin LEV_CORPUS: se omite");
        return;
    };
    let t = std::time::Instant::now();
    let (mut n, mut k, mut bytes, mut texto) = (0, lev_wasm::Recuento::default(), 0, 0);
    for f in std::fs::read_to_string(l).unwrap().lines() {
        let Ok(b) = std::fs::read(f) else { continue };
        // Los mayores se miden aparte.
        if b.len() > 40_000_000 {
            continue;
        }
        if let Ok((s, r)) = lev_wasm::decompilar_con_recuento(&b) {
            n += 1;
            bytes += b.len();
            texto += s.archivos.iter().map(|a| a.texto.len()).sum::<usize>();
            k.recuperadas += r.recuperadas;
            k.fallidas += r.fallidas;
            k.saltos += r.saltos;
        }
    }
    println!("{n} módulos ({} MB → {} MB de C): {} funciones recuperadas, {} desensambladas, {} goto; {:.1} s", bytes >> 20, texto >> 20, k.recuperadas, k.fallidas, k.saltos, t.elapsed().as_secs_f64());
    assert!(k.recuperadas > k.fallidas * 20);
}
