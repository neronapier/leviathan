//! Reglas de reescritura. Cada una se escribe una vez y se instancia para los anchos que admite.
//!
//! Notación: `(op a b)`; los operandos de una comparación, extensión o truncamiento llevan el ancho detrás
//! (`eq.W`, `zext.C`...: ancho de los operandos). `W` es el ancho mayor y `C` el menor. Las variables que
//! empiezan por k, j o m solo casan con constantes; una variable de otro ancho lo indica (`x:C`). Los
//! cálculos entre constantes del lado derecho los pliega el propio e-grafo, así que lo que se demuestra vale
//! para cualquier valor de ellas que cumpla la condición.
use crate::lengua::*;
use egg::{ENodeOrVar, Id, Language, Pattern, RecExpr, Rewrite, Subst, Symbol, Var};
use lev_nucleo::ir::{B, U, masc};
use rustc_hash::FxHashMap;
use std::sync::{Arc, OnceLock};

/// Anchos en que se instancia una regla.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Anchos {
    /// W en 1, 8, 16, 32, 64
    Todos,
    /// W en 8, 16, 32, 64
    Enteros,
    /// Solo un bit.
    Bit,
    /// W en 8..64 con C menor, incluido 1.
    Pares,
    /// Como `Pares`, con C de 8 en adelante.
    ParesEnteros,
    /// W en 8..64 con C = 1.
    ConBit,
    /// Tres anchos W > C > D.
    Ternas,
}
impl Anchos {
    pub fn lista(self) -> Vec<(u8, u8, u8)> {
        let e = [8u8, 16, 32, 64];
        let pares = |min: u8| e.iter().flat_map(|w| [1, 8, 16, 32].into_iter().filter(|c| c < w && *c >= min).map(|c| (*w, c, c))).collect();
        match self {
            Anchos::Todos => [1, 8, 16, 32, 64].map(|w| (w, w, w)).to_vec(),
            Anchos::Enteros => e.map(|w| (w, w, w)).to_vec(),
            Anchos::Bit => vec![(1, 1, 1)],
            Anchos::Pares => pares(1),
            Anchos::ParesEnteros => pares(8),
            Anchos::ConBit => e.map(|w| (w, 1, 1)).to_vec(),
            Anchos::Ternas => e.iter().flat_map(|w| e.iter().filter(move |c| *c < w).flat_map(move |c| [1u8, 8, 16].into_iter().filter(move |d| d < c).map(move |d| (*w, *c, d)))).collect(),
        }
    }
}
use Anchos::*;

/// (nombre, anchos, lado izquierdo, lado derecho, condiciones sobre las constantes)
pub type Fila = (&'static str, Anchos, &'static str, &'static str, &'static [&'static str]);
#[rustfmt::skip]
pub const REGLAS: &[Fila] = &[
    // Orden y agrupación.
    ("add-conmuta", Enteros, "(add x y)", "(add y x)", &[]),
    ("mul-conmuta", Enteros, "(mul x y)", "(mul y x)", &[]),
    ("mulhu-conmuta", Enteros, "(mulhu x y)", "(mulhu y x)", &[]),
    ("mulhs-conmuta", Enteros, "(mulhs x y)", "(mulhs y x)", &[]),
    ("and-conmuta", Todos, "(and x y)", "(and y x)", &[]),
    ("or-conmuta", Todos, "(or x y)", "(or y x)", &[]),
    ("xor-conmuta", Todos, "(xor x y)", "(xor y x)", &[]),
    ("eq-conmuta", Todos, "(eq.W x y)", "(eq.W y x)", &[]),
    ("add-asocia", Enteros, "(add (add x y) z)", "(add x (add y z))", &[]),
    ("and-asocia", Todos, "(and (and x y) z)", "(and x (and y z))", &[]),
    ("or-asocia", Todos, "(or (or x y) z)", "(or x (or y z))", &[]),
    ("xor-asocia", Todos, "(xor (xor x y) z)", "(xor x (xor y z))", &[]),
    // Identidades.
    ("add-0", Enteros, "(add x 0)", "x", &[]),
    ("sub-0", Enteros, "(sub x 0)", "x", &[]),
    ("sub-x", Enteros, "(sub x x)", "0", &[]),
    ("mul-0", Enteros, "(mul x 0)", "0", &[]),
    ("mul-1", Enteros, "(mul x 1)", "x", &[]),
    ("and-x", Todos, "(and x x)", "x", &[]),
    ("and-0", Todos, "(and x 0)", "0", &[]),
    ("and-1s", Todos, "(and x -1)", "x", &[]),
    ("and-no", Todos, "(and x (not x))", "0", &[]),
    ("or-x", Todos, "(or x x)", "x", &[]),
    ("or-0", Todos, "(or x 0)", "x", &[]),
    ("or-1s", Todos, "(or x -1)", "-1", &[]),
    ("or-no", Todos, "(or x (not x))", "-1", &[]),
    ("xor-x", Todos, "(xor x x)", "0", &[]),
    ("xor-0", Todos, "(xor x 0)", "x", &[]),
    ("xor-1s", Todos, "(xor x -1)", "(not x)", &[]),
    ("xor-no", Todos, "(xor x (not y))", "(not (xor x y))", &[]),
    ("xor-anula", Todos, "(xor x (xor x y))", "y", &[]),
    ("no-no", Todos, "(not (not x))", "x", &[]),
    ("neg-neg", Enteros, "(neg (neg x))", "x", &[]),
    ("shl-0", Enteros, "(shl x 0)", "x", &[]),
    ("shr-0", Enteros, "(shr x 0)", "x", &[]),
    ("sar-0", Enteros, "(sar x 0)", "x", &[]),
    ("si-x", Todos, "(si b:1 x x)", "x", &[]),
    ("si-1", Todos, "(si 1 x y)", "x", &[]),
    ("si-0", Todos, "(si 0 x y)", "y", &[]),
    // Sumas y negaciones.
    ("sub-a-neg", Enteros, "(sub x y)", "(add x (neg y))", &[]),
    ("neg-a-sub", Enteros, "(add x (neg y))", "(sub x y)", &[]),
    ("0-sub", Enteros, "(sub 0 x)", "(neg x)", &[]),
    ("neg-sub", Enteros, "(neg (sub x y))", "(sub y x)", &[]),
    ("neg-add-k", Enteros, "(neg (add x k))", "(sub (neg k) x)", &[]),
    ("no-mas-1", Enteros, "(add (not x) 1)", "(neg x)", &[]),
    ("neg-menos-1", Enteros, "(add (neg x) -1)", "(not x)", &[]),
    ("no-de-menos-1", Enteros, "(not (add x -1))", "(neg x)", &[]),
    ("sub-no", Enteros, "(sub x (not y))", "(add (add x y) 1)", &[]),
    ("k-sub-k", Enteros, "(sub k (add x j))", "(sub (sub k j) x)", &[]),
    ("add-k-k", Enteros, "(add (add x k) j)", "(add x (add k j))", &[]),
    ("add-k-fuera", Enteros, "(add (add x k) y)", "(add (add x y) k)", &[]),
    ("add-sub", Enteros, "(add y (sub x y))", "x", &[]),
    ("sub-add", Enteros, "(sub (add x y) y)", "x", &[]),
    // Productos.
    ("doble", Enteros, "(add x x)", "(mul x 2)", &[]),
    ("shl-a-mul", Enteros, "(shl x k)", "(mul x (shl 1 k))", &[]),
    ("mul-mas-1", Enteros, "(add (mul x k) x)", "(mul x (add k 1))", &[]),
    ("mul-menos-1", Enteros, "(sub (mul x k) x)", "(mul x (sub k 1))", &[]),
    ("mul-1-menos", Enteros, "(sub x (mul x k))", "(mul x (sub 1 k))", &[]),
    ("mul-k-k", Enteros, "(mul (mul x k) j)", "(mul x (mul k j))", &[]),
    ("mul-neg", Enteros, "(mul (neg x) y)", "(neg (mul x y))", &[]),
    ("mul-neg-k", Enteros, "(mul x k)", "(neg (mul x (neg k)))", &["(slt.W k 0)"]),
    ("factor", Enteros, "(add (mul x y) (mul x z))", "(mul x (add y z))", &[]),
    ("factor-sub", Enteros, "(sub (mul x y) (mul x z))", "(mul x (sub y z))", &[]),
    // Desplazamientos.
    ("shr-shl", Enteros, "(shr (shl x k) k)", "(and x (shr -1 k))", &[]),
    ("shl-shr", Enteros, "(shl (shr x k) k)", "(and x (shl -1 k))", &[]),
    ("shr-exceso", Enteros, "(shr x k)", "0", &["(not (ult.W k w))"]),
    // Rotaciones escritas con + o ^ en vez de |.
    ("rota-add", Enteros, "(add (shl x k) (shr y j))", "(or (shl x k) (shr y j))", &["(eq.W (add k j) w)", "(ult.W k w)"]),
    ("rota-xor", Enteros, "(xor (shl x k) (shr y j))", "(or (shl x k) (shr y j))", &["(eq.W (add k j) w)", "(ult.W k w)"]),
    ("rota-var", Enteros, "(si (eq.W (and y w-1) 0) x (or (shl x (and y w-1)) (shr x (sub w (and y w-1)))))",
        "(or (shl x (and y w-1)) (shr x (and (neg y) w-1)))", &[]),
    ("ult-o-igual", Enteros, "(or (ult.W (add x j) k) (eq.W x m))", "(ult.W (add x j) (add k 1))", &["(eq.W (add m j) k)", "(not (eq.W k -1))"]),
    ("rota", Enteros, "(or (shl x k) (shr x j))", "(rotl x k)", &["(eq.W (add k j) w)", "(ult.W k w)"]),
    ("rota-n", Enteros, "(or (shl x (and y w-1)) (shr x (and (neg y) w-1)))", "(rotl x y)", &[]),
    // Aritmética mixta booleana.
    ("mba-suma-xor", Enteros, "(add (xor x y) (mul (and x y) 2))", "(add x y)", &[]),
    ("mba-suma-or", Enteros, "(add (or x y) (and x y))", "(add x y)", &[]),
    ("mba-xor", Enteros, "(sub (or x y) (and x y))", "(xor x y)", &[]),
    ("mba-or", Enteros, "(sub (add x y) (and x y))", "(or x y)", &[]),
    ("mba-and", Enteros, "(sub (add x y) (or x y))", "(and x y)", &[]),
    ("mba-xor-2", Enteros, "(sub (add x y) (mul (and x y) 2))", "(xor x y)", &[]),
    ("mba-resta", Enteros, "(sub (xor x y) (mul (and (not x) y) 2))", "(sub x y)", &[]),
    ("mba-quita", Enteros, "(sub x (and x y))", "(and x (not y))", &[]),
    ("mba-quita-or", Enteros, "(sub (or x y) y)", "(and x (not y))", &[]),
    ("or-xor", Todos, "(or (and x y) (xor x y))", "(or x y)", &[]),
    ("add-xor", Enteros, "(add (and x y) (xor x y))", "(or x y)", &[]),
    ("xor-de-or", Todos, "(xor (or x y) (and x y))", "(xor x y)", &[]),
    ("xor-de-and", Todos, "(or (and x (not y)) (and (not x) y))", "(xor x y)", &[]),
    ("xor-de-and-2", Todos, "(and (or x y) (not (and x y)))", "(xor x y)", &[]),
    ("xor-de-and-3", Todos, "(and (or x y) (or (not x) (not y)))", "(xor x y)", &[]),
    ("parte", Todos, "(or (and x y) (and x (not y)))", "x", &[]),
    ("absorbe-and", Todos, "(and x (or x y))", "x", &[]),
    ("absorbe-or", Todos, "(or x (and x y))", "x", &[]),
    ("morgan-and", Todos, "(not (and x y))", "(or (not x) (not y))", &[]),
    ("morgan-or", Todos, "(not (or x y))", "(and (not x) (not y))", &[]),
    ("morgan-and-2", Todos, "(or (not x) (not y))", "(not (and x y))", &[]),
    ("morgan-or-2", Todos, "(and (not x) (not y))", "(not (or x y))", &[]),
    ("reparte", Todos, "(or (and x y) (and x z))", "(and x (or y z))", &[]),
    ("reparte-xor", Todos, "(xor (and x y) (and x z))", "(and x (xor y z))", &[]),
    ("and-k-k", Todos, "(and (and x k) j)", "(and x (and k j))", &[]),
    ("or-k-k", Todos, "(or (or x k) j)", "(or x (or k j))", &[]),
    ("xor-k-k", Todos, "(xor (xor x k) j)", "(xor x (xor k j))", &[]),
    // Máscaras hechas con el signo o con una condición.
    ("signo-mascara", Enteros, "(sar x w-1)", "(sext.1 (slt.W x 0))", &[]),
    ("signo-bit", Enteros, "(shr x w-1)", "(zext.1 (slt.W x 0))", &[]),
    ("signo-sar", Enteros, "(slt.W (sar x k) 0)", "(slt.W x 0)", &[]),
    ("neg-bit", ConBit, "(neg (zext.C b:C))", "(sext.C b:C)", &[]),
    ("menos-bit", ConBit, "(add (zext.C b:C) -1)", "(sext.C (not b:C))", &[]),
    ("mascara-and", ConBit, "(and x (sext.C b:C))", "(si b:C x 0)", &[]),
    ("mascara-or", ConBit, "(or x (sext.C b:C))", "(si b:C -1 x)", &[]),
    ("mascara-xor", ConBit, "(xor x (sext.C b:C))", "(si b:C (not x) x)", &[]),
    ("mascara-add", ConBit, "(add x (sext.C b:C))", "(si b:C (add x -1) x)", &[]),
    ("mascara-sub", ConBit, "(sub x (sext.C b:C))", "(si b:C (add x 1) x)", &[]),
    ("mascara-si-sub", ConBit, "(sub (si b:C x y) (sext.C b:C))", "(si b:C (add x 1) y)", &[]),
    ("mascara-si-add", ConBit, "(add (si b:C x y) (sext.C b:C))", "(si b:C (add x -1) y)", &[]),
    ("mascara-si-xor", ConBit, "(xor (si b:C x y) (sext.C b:C))", "(si b:C (not x) y)", &[]),
    ("mascara-shr", ConBit, "(shr (sext.C b:C) k)", "(si b:C (shr -1 k) 0)", &[]),
    ("mascara-doble", ConBit, "(or (si b:C x 0) (si b:C 0 y))", "(si b:C x y)", &[]),
    ("si-add", Enteros, "(add x (si b:1 y 0))", "(si b:1 (add x y) x)", &[]),
    ("si-sub", Enteros, "(sub x (si b:1 y 0))", "(si b:1 (sub x y) x)", &[]),
    ("si-xor", Enteros, "(xor x (si b:1 y 0))", "(si b:1 (xor x y) x)", &[]),
    ("si-or", Enteros, "(or x (si b:1 y 0))", "(si b:1 (or x y) x)", &[]),
    // Elecciones.
    ("si-no", Todos, "(si (not b:1) x y)", "(si b:1 y x)", &[]),
    ("si-bit", ConBit, "(si b:C 1 0)", "(zext.C b:C)", &[]),
    ("si-bit-no", ConBit, "(si b:C 0 1)", "(zext.C (not b:C))", &[]),
    ("si-mascara", ConBit, "(si b:C -1 0)", "(sext.C b:C)", &[]),
    ("si-1-0", Bit, "(si b 1 0)", "b", &[]),
    ("si-0-1", Bit, "(si b 0 1)", "(not b)", &[]),
    ("si-1-x", Bit, "(si b 1 x)", "(or b x)", &[]),
    ("si-x-0", Bit, "(si b x 0)", "(and b x)", &[]),
    ("abs-neg", Enteros, "(si (slt.W (neg x) 0) x (neg x))", "(si (slt.W x 0) (neg x) x)", &[]),
    ("abs-pos", Enteros, "(si (slt.W 0 x) x (neg x))", "(si (slt.W x 0) (neg x) x)", &[]),
    ("min-si", Enteros, "(si (slt.W y x) y x)", "(si (slt.W x y) x y)", &[]),
    ("max-si", Enteros, "(si (slt.W y x) x y)", "(si (slt.W x y) y x)", &[]),
    ("umin-si", Enteros, "(si (ult.W y x) y x)", "(si (ult.W x y) x y)", &[]),
    ("umax-si", Enteros, "(si (ult.W y x) x y)", "(si (ult.W x y) y x)", &[]),
    // Comparaciones.
    ("eq-x", Todos, "(eq.W x x)", "1", &[]),
    ("eq-sub", Enteros, "(eq.W (sub x y) 0)", "(eq.W x y)", &[]),
    ("eq-xor", Todos, "(eq.W (xor x y) 0)", "(eq.W x y)", &[]),
    ("eq-add-k", Enteros, "(eq.W (add x k) j)", "(eq.W x (sub j k))", &[]),
    ("eq-xor-k", Todos, "(eq.W (xor x k) j)", "(eq.W x (xor k j))", &[]),
    ("eq-no-k", Todos, "(eq.W (not x) k)", "(eq.W x (not k))", &[]),
    ("eq-neg-k", Enteros, "(eq.W (neg x) k)", "(eq.W x (neg k))", &[]),
    ("eq-add-x", Enteros, "(eq.W (add x y) x)", "(eq.W y 0)", &[]),
    ("eq-1", Bit, "(eq.W b 1)", "b", &[]),
    ("eq-0", Bit, "(eq.W b 0)", "(not b)", &[]),
    ("eq-bits", Bit, "(eq.W b d)", "(not (xor b d))", &[]),
    ("ult-1", Enteros, "(ult.W x 1)", "(eq.W x 0)", &[]),
    ("0-ult", Enteros, "(ult.W 0 x)", "(not (eq.W x 0))", &[]),
    ("slt-1", Enteros, "(slt.W x 1)", "(not (slt.W 0 x))", &[]),
    ("m1-slt", Enteros, "(slt.W -1 x)", "(not (slt.W x 0))", &[]),
    ("ult-signo", Enteros, "(ult.W x signo)", "(not (slt.W x 0))", &[]),
    ("eq-0-o-1", Enteros, "(or (eq.W x 0) (eq.W x 1))", "(ult.W x 2)", &[]),
    ("slt-o-eq", Enteros, "(or (slt.W x y) (eq.W x y))", "(not (slt.W y x))", &[]),
    ("ult-o-eq", Enteros, "(or (ult.W x y) (eq.W x y))", "(not (ult.W y x))", &[]),
    ("slt-y-ne", Enteros, "(and (not (slt.W x y)) (not (eq.W x y)))", "(slt.W y x)", &[]),
    ("ult-y-ne", Enteros, "(and (not (ult.W x y)) (not (eq.W x y)))", "(ult.W y x)", &[]),
    ("sf-of", Enteros, "(xor (slt.W (sub x y) 0) (slt.W (and (xor x y) (xor x (sub x y))) 0))", "(slt.W x y)", &[]),
    ("sesgo-xor", Enteros, "(ult.W (xor x signo) (xor y signo))", "(slt.W x y)", &[]),
    ("sesgo-add", Enteros, "(ult.W (add x signo) (add y signo))", "(slt.W x y)", &[]),
    ("sesgo-xor-k", Enteros, "(ult.W (xor x signo) k)", "(slt.W x (xor k signo))", &[]),
    ("sesgo-add-k", Enteros, "(ult.W (add x signo) k)", "(slt.W x (add k signo))", &[]),
    ("sesgo-inverso", Enteros, "(slt.W (xor x signo) (xor y signo))", "(ult.W x y)", &[]),
    // Extensiones y truncamientos.
    ("trunc-zext", Pares, "(trunc.C (zext.C x:C))", "x:C", &[]),
    ("trunc-sext", Pares, "(trunc.C (sext.C x:C))", "x:C", &[]),
    ("trunc-trunc", Ternas, "(trunc.CD (trunc.C x))", "(trunc.D x)", &[]),
    ("zext-zext", Ternas, "(zext.C (zext.D x:D))", "(zext.D x:D)", &[]),
    ("sext-sext", Ternas, "(sext.C (sext.D x:D))", "(sext.D x:D)", &[]),
    ("sext-zext", Ternas, "(sext.C (zext.D x:D))", "(zext.D x:D)", &[]),
    ("trunc-zext-corto", Ternas, "(trunc.C (zext.D x:D))", "(zext.D x:D)", &[]),
    ("trunc-sext-corto", Ternas, "(trunc.C (sext.D x:D))", "(sext.D x:D)", &[]),
    ("trunc-zext-largo", Ternas, "(trunc.D (zext.C x:C))", "(trunc.CD x:C)", &[]),
    ("trunc-sext-largo", Ternas, "(trunc.D (sext.C x:C))", "(trunc.CD x:C)", &[]),
    ("mascara-trunc", Pares, "(and x mascara)", "(zext.C (trunc.C x))", &[]),
    ("trunc-add", ParesEnteros, "(trunc.C (add x y))", "(add (trunc.C x) (trunc.C y))", &[]),
    ("trunc-sub", ParesEnteros, "(trunc.C (sub x y))", "(sub (trunc.C x) (trunc.C y))", &[]),
    ("trunc-mul", ParesEnteros, "(trunc.C (mul x y))", "(mul (trunc.C x) (trunc.C y))", &[]),
    ("trunc-and", Pares, "(trunc.C (and x y))", "(and (trunc.C x) (trunc.C y))", &[]),
    ("trunc-or", Pares, "(trunc.C (or x y))", "(or (trunc.C x) (trunc.C y))", &[]),
    ("trunc-xor", Pares, "(trunc.C (xor x y))", "(xor (trunc.C x) (trunc.C y))", &[]),
    ("trunc-no", Pares, "(trunc.C (not x))", "(not (trunc.C x))", &[]),
    ("trunc-neg", ParesEnteros, "(trunc.C (neg x))", "(neg (trunc.C x))", &[]),
    ("trunc-si", Pares, "(trunc.C (si b:1 x y))", "(si b:1 (trunc.C x) (trunc.C y))", &[]),
    ("zext-and", Pares, "(and (zext.C x:C) (zext.C y:C))", "(zext.C (and x:C y:C))", &[]),
    ("zext-or", Pares, "(or (zext.C x:C) (zext.C y:C))", "(zext.C (or x:C y:C))", &[]),
    ("zext-xor", Pares, "(xor (zext.C x:C) (zext.C y:C))", "(zext.C (xor x:C y:C))", &[]),
    ("zext-no", ConBit, "(xor (zext.C b:C) 1)", "(zext.C (not b:C))", &[]),
    ("1-zext", ConBit, "(sub 1 (zext.C b:C))", "(zext.C (not b:C))", &[]),
    ("eq-zext", Pares, "(eq.W (zext.C x:C) (zext.C y:C))", "(eq.C x:C y:C)", &[]),
    ("eq-sext", Pares, "(eq.W (sext.C x:C) (sext.C y:C))", "(eq.C x:C y:C)", &[]),
    ("ult-zext", Pares, "(ult.W (zext.C x:C) (zext.C y:C))", "(ult.C x:C y:C)", &[]),
    ("slt-zext", Pares, "(slt.W (zext.C x:C) (zext.C y:C))", "(ult.C x:C y:C)", &[]),
    ("slt-sext", ParesEnteros, "(slt.W (sext.C x:C) (sext.C y:C))", "(slt.C x:C y:C)", &[]),
    ("eq-zext-k", Pares, "(eq.W (zext.C x:C) k)", "(eq.C x:C (trunc.C k))", &["(eq.W (and k mascara) k)"]),
    ("ult-zext-k", Pares, "(ult.W (zext.C x:C) k)", "(ult.C x:C (trunc.C k))", &["(eq.W (and k mascara) k)"]),
    ("slt-zext-k", Pares, "(slt.W (zext.C x:C) k)", "(ult.C x:C (trunc.C k))", &["(eq.W (and k mascara) k)"]),
    ("eq-sext-k", ParesEnteros, "(eq.W (sext.C x:C) k)", "(eq.C x:C (trunc.C k))", &["(eq.W (sext.C (trunc.C k)) k)"]),
    ("slt-sext-k", ParesEnteros, "(slt.W (sext.C x:C) k)", "(slt.C x:C (trunc.C k))", &["(eq.W (sext.C (trunc.C k)) k)"]),
    ("sar-shl", ParesEnteros, "(sar (shl x w-c) w-c)", "(sext.C (trunc.C x))", &[]),
    ("shr-shl-zext", ParesEnteros, "(shr (shl x w-c) w-c)", "(zext.C (trunc.C x))", &[]),
    ("signo-alto", ParesEnteros, "(trunc.C (shr x w-1))", "(zext.1 (slt.W x 0))", &[]),
    // Restos.
    ("resto-u", Enteros, "(sub x (mul (divu x k) k))", "(restou x k)", &["(not (eq.W k 0))"]),
    ("resto-s", Enteros, "(sub x (mul (divs x k) k))", "(restos x k)", &["(not (eq.W k 0))", "(not (eq.W k -1))"]),
    ("resto-de-resto", Enteros, "(sub x (restou x k))", "(mul (divu x k) k)", &["(not (eq.W k 0))"]),
];

/// Una regla ya instanciada para unos anchos.
#[derive(Clone)]
pub struct Regla {
    pub nombre: String,
    pub izq: Patron,
    pub der: Patron,
    pub cond: Vec<Patron>,
    /// Ancho de cada variable.
    pub vars: Vec<(Var, u8)>,
}
pub fn es_constante(v: Var) -> bool {
    v.to_string().starts_with(['?', 'k', 'j', 'm']) && v.to_string().trim_start_matches('?').starts_with(['k', 'j', 'm'])
}

/// Lector de la notación de las reglas.
pub struct Lector<'a> {
    pub w: u8,
    pub c: u8,
    pub d: u8,
    pub vars: &'a mut Vec<(Var, u8)>,
}
impl Lector<'_> {
    pub fn leer(&mut self, s: &str, ancho: u8) -> Result<Patron, String> {
        let t = s.replace('(', " ( ").replace(')', " ) ");
        let t: Vec<&str> = t.split_whitespace().collect();
        let (mut p, mut i) = (Patron::default(), 0);
        self.termino(&t, &mut i, ancho, &mut p)?;
        if i == t.len() { Ok(p) } else { Err(format!("sobra texto en «{s}»")) }
    }
    fn termino(&mut self, t: &[&str], i: &mut usize, w: u8, p: &mut Patron) -> Result<Id, String> {
        let x = *t.get(*i).ok_or("falta un término")?;
        *i += 1;
        if x != "(" {
            return self.hoja(x, w, p);
        }
        let nombre = *t.get(*i).ok_or("falta la operación")?;
        *i += 1;
        let (base, ancho) = nombre.split_once('.').unwrap_or((nombre, ""));
        let wa = match ancho {
            "" => w,
            "W" => self.w,
            "C" => self.c,
            "D" | "CD" => self.d,
            "1" => 1,
            _ => return Err(format!("ancho desconocido en {nombre}")),
        };
        // Resultado y operandos: por defecto, el ancho que pide quien lo usa.
        let (op, w, wa, n) = match base {
            "not" => (Op::Un(U::Not), w, w, 1),
            "neg" => (Op::Un(U::Neg), w, w, 1),
            "zext" => (Op::Un(U::Zext), w, wa, 1),
            "sext" => (Op::Un(U::Sext), w, wa, 1),
            // En `trunc.C` el ancho escrito es el del resultado; el operando es el mayor (`trunc.CD`: de C a D).
            "trunc" => (Op::Un(U::Trunc), wa, if ancho == "CD" { self.c } else { self.w }, 1),
            "rotl" => (Op::Rota, w, w, 2),
            "eq" => (Op::Bin(B::Eq), 1, wa, 2),
            "ult" => (Op::Bin(B::Ult), 1, wa, 2),
            "slt" => (Op::Bin(B::Slt), 1, wa, 2),
            "si" => (Op::Si, w, 1, 3),
            "divu" => (Op::Div { signo: false }, w, w, 2),
            "divs" => (Op::Div { signo: true }, w, w, 2),
            "restou" => (Op::Resto { signo: false }, w, w, 2),
            "restos" => (Op::Resto { signo: true }, w, w, 2),
            _ => {
                let b = match base {
                    "add" => B::Add, "sub" => B::Sub, "mul" => B::Mul, "mulhu" => B::MulHU, "mulhs" => B::MulHS, "and" => B::And,
                    "or" => B::Or, "xor" => B::Xor, "shl" => B::Shl, "shr" => B::Shr, "sar" => B::Sar,
                    _ => return Err(format!("operación desconocida: {base}")),
                };
                (Op::Bin(b), w, w, 2)
            }
        };
        let mut h = vec![];
        for k in 0..n {
            h.push(self.termino(t, i, if op == Op::Si && k > 0 { w } else { wa }, p)?);
        }
        if t.get(*i) != Some(&")") {
            return Err(format!("falta un paréntesis tras {base}"));
        }
        *i += 1;
        Ok(p.add(ENodeOrVar::ENode(E::nuevo(op, w, wa, &h))))
    }
    fn hoja(&mut self, x: &str, w: u8, p: &mut Patron) -> Result<Id, String> {
        let k = match x {
            "-1" => Some(u64::MAX),
            "w" => Some(self.w as u64),
            "w-1" => Some(self.w as u64 - 1),
            "c" => Some(self.c as u64),
            "2c" => Some(2 * self.c as u64),
            "c-1" => Some(self.c as u64 - 1),
            "w-c" => Some((self.w - self.c) as u64),
            "signo" => Some(1 << (w - 1)),
            "mascara" => Some(masc(self.c)),
            _ => x.parse().ok(),
        };
        if let Some(k) = k {
            return Ok(p.add(ENodeOrVar::ENode(E::k(k, w))));
        }
        let (n, a) = x.split_once(':').unwrap_or((x, ""));
        let a = match a { "" => w, "C" => self.c, "D" => self.d, "1" => 1, _ => return Err(format!("ancho desconocido en {x}")) };
        let v: Var = format!("?{n}").parse().map_err(|_| format!("variable mal escrita: {n}"))?;
        if a != w {
            return Err(format!("{x} se usa con {w} bits"));
        }
        match self.vars.iter().find(|y| y.0 == v) {
            Some(y) if y.1 != a => return Err(format!("{x} aparece con dos anchos")),
            Some(_) => {}
            None => self.vars.push((v, a)),
        }
        Ok(p.add(ENodeOrVar::Var(v)))
    }
}

/// Ancho del resultado de un término: lo dice la primera operación que lo fija.
fn ancho_raiz(s: &str, (w, c, d): (u8, u8, u8)) -> u8 {
    let t = s.replace('(', " ");
    for x in t.split_whitespace() {
        if x == "trunc.D" || x == "trunc.CD" {
            return d;
        }
        match x.split('.').next().unwrap_or("") {
            "eq" | "ult" | "slt" => return 1,
            "trunc" => return c,
            // La condición no dice nada del resultado: basta con que ninguna regla empiece por otra cosa.
            "and" | "or" | "xor" | "not" => continue,
            _ => return w,
        }
    }
    w
}
pub fn instanciar(f: &Fila) -> Result<Vec<Regla>, String> {
    f.1.lista().into_iter().map(|a| instanciar_en(f.0, a, f.2, f.3, f.4)).collect()
}
pub fn instanciar_en(nombre: &str, (w, c, d): (u8, u8, u8), izq: &str, der: &str, cond: &[&str]) -> Result<Regla, String> {
    let mut vars = vec![];
    let mut l = Lector { w, c, d, vars: &mut vars };
    let res = ancho_raiz(izq, (w, c, d));
    let e = |x: String| format!("{nombre} a {w}/{c}/{d}: {x}");
    let (izq, der) = (l.leer(izq, res).map_err(e)?, l.leer(der, res).map_err(e)?);
    let cond = cond.iter().map(|x| l.leer(x, 1)).collect::<Result<_, _>>().map_err(e)?;
    Ok(Regla { nombre: format!("{nombre}/{w}/{c}/{d}"), izq, der, cond, vars })
}

/// Aplica el lado derecho si las constantes lo son y cumplen las condiciones.
struct Aplica {
    der: Pattern<E>,
    cond: Vec<Patron>,
    fijas: Vec<Var>,
}
/// Valor de un patrón cuyas variables son todas constantes.
pub fn valor(p: &Patron, k: &FxHashMap<Var, u64>) -> Option<u64> {
    let mut v: Vec<u64> = vec![];
    for e in p.as_ref() {
        v.push(match e {
            ENodeOrVar::Var(x) => *k.get(x)?,
            ENodeOrVar::ENode(e) => {
                let h: Vec<u64> = e.children().iter().map(|i| v[usize::from(*i)]).collect();
                evaluar(e, &h)?
            }
        });
    }
    v.last().copied()
}
pub fn constantes(g: &GrafoE, s: &Subst, vars: &[Var]) -> Option<FxHashMap<Var, u64>> {
    vars.iter().map(|v| Some((*v, g[*s.get(*v)?].data?))).collect()
}
impl egg::Applier<E, Constantes> for Aplica {
    fn apply_one(&self, g: &mut GrafoE, clase: Id, s: &Subst, ast: Option<&egg::PatternAst<E>>, regla: Symbol) -> Vec<Id> {
        let Some(k) = constantes(g, s, &self.fijas) else { return vec![] };
        if !self.cond.iter().all(|c| valor(c, &k) == Some(1)) {
            return vec![];
        }
        self.der.apply_one(g, clase, s, ast, regla)
    }
    fn vars(&self) -> Vec<Var> {
        self.der.vars()
    }
}
impl Regla {
    fn compilar(&self) -> Result<Rewrite<E, Constantes>, String> {
        let izq = Pattern::new(self.izq.clone());
        let fijas = izq.vars().into_iter().filter(|v| es_constante(*v)).collect();
        Rewrite::new(self.nombre.clone(), izq, Aplica { der: Pattern::new(self.der.clone()), cond: self.cond.clone(), fijas })
    }
}

/// Todas las reglas, instanciadas.
pub fn todas() -> &'static [Regla] {
    static R: OnceLock<Vec<Regla>> = OnceLock::new();
    R.get_or_init(|| REGLAS.iter().flat_map(|f| instanciar(f).unwrap_or_default()).collect())
}
pub type Reescrituras = Vec<Rewrite<E, Constantes>>;
pub fn compiladas() -> Arc<Reescrituras> {
    static R: OnceLock<Arc<Reescrituras>> = OnceLock::new();
    R.get_or_init(|| Arc::new(todas().iter().filter_map(|r| r.compilar().ok()).collect())).clone()
}
/// Patrón con las constantes ya puestas en lugar de sus variables.
pub fn fijar(p: &Patron, k: &FxHashMap<Var, u64>, vars: &[(Var, u8)]) -> Patron {
    let v: Vec<ENodeOrVar<E>> = p
        .as_ref()
        .iter()
        .map(|e| match e {
            ENodeOrVar::Var(x) => match (k.get(x), vars.iter().find(|y| y.0 == *x)) {
                (Some(k), Some(y)) => ENodeOrVar::ENode(E::k(*k, y.1)),
                _ => e.clone(),
            },
            _ => e.clone(),
        })
        .collect();
    RecExpr::from(v)
}
