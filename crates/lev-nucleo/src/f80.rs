//! Aritmética exacta de 80 bits (x87): precisión de 64 bits y redondeo al más cercano, al par.
//! La carga útil de los NaN no se conserva: todo resultado que es NaN es el NaN por defecto.

/// Signo y exponente (16 bits) y significando con bit entero explícito.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct F80 {
    pub m: u64,
    pub se: u16,
}
pub const NAN: F80 = F80 { m: 0xc000_0000_0000_0000, se: 0xffff };

/// Operaciones de la IR sobre valores de 80 bits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub enum X {
    Suma, Resta, Mul, Div, Raiz,
    /// a * 2^trunc(b)
    Escala,
    /// Resto exacto de la división truncada, con el signo de `a`.
    Resto,
    /// Redondeo a entero y conversión a entero: 0 al par, 1 abajo, 2 arriba, 3 hacia cero.
    Redondeo(u8), AEntero(u8),
    DeEntero, DeF32, DeF64, AF32, AF64,
    Igual, Menor, Desord,
}

enum Clase {
    Nan,
    Inf,
    Cero,
    /// Valor = significando (bit alto a 1) por 2^q.
    Num(u64, i32),
}
const BIAS: i32 = 16383;

/// Redondea sig * 2^q (más algo menor que una unidad si `resto`) a `p` bits.
/// Devuelve el significando y el exponente con sesgo; 0 si es subnormal, `2 * bias + 1` si desborda.
fn redondea(sig: u128, q: i32, resto: bool, p: u32, bias: i32) -> (u64, i32) {
    let lz = sig.leading_zeros();
    let (mut s, mut e, mut resto) = (sig << lz, q - lz as i32 + 127 + bias, resto);
    let sub = e <= 0;
    if sub {
        let n = (1 - e) as u32;
        resto |= n > 127 || s & ((1 << n) - 1) != 0;
        s = if n > 127 { 0 } else { s >> n };
        e = 0;
    }
    let corte = 128 - p;
    let (mut m, bajo, medio) = ((s >> corte) as u64, s & ((1 << corte) - 1), 1u128 << (corte - 1));
    if bajo > medio || bajo == medio && (resto || m & 1 == 1) {
        let tope = if p == 64 { u64::MAX } else { (1 << p) - 1 };
        if m == tope {
            m = 1 << (p - 1);
            e += 1;
        } else {
            m += 1;
            if sub && m >> (p - 1) == 1 {
                e = 1;
            }
        }
    }
    if e > 2 * bias { (1 << (p - 1), 2 * bias + 1) } else { (m, e) }
}

impl F80 {
    pub fn nuevo(m: u64, se: u64) -> Self {
        F80 { m, se: se as u16 }
    }
    fn neg(self) -> bool {
        self.se >> 15 == 1
    }
    fn clase(self) -> Clase {
        let e = (self.se & 0x7fff) as i32;
        match (e, self.m) {
            (0x7fff, 0x8000_0000_0000_0000) => Clase::Inf,
            (0x7fff, _) => Clase::Nan,
            (0, 0) => Clase::Cero,
            (0, m) => { let z = m.leading_zeros(); Clase::Num(m << z, 1 - BIAS - 63 - z as i32) }
            // Codificaciones que el procesador no admite.
            (_, m) if m >> 63 == 0 => Clase::Nan,
            (e, m) => Clase::Num(m, e - BIAS - 63),
        }
    }
    pub fn es_nan(self) -> bool {
        matches!(self.clase(), Clase::Nan)
    }
    fn cero(n: bool) -> F80 {
        F80 { m: 0, se: (n as u16) << 15 }
    }
    fn inf(n: bool) -> F80 {
        F80 { m: 1 << 63, se: (n as u16) << 15 | 0x7fff }
    }
    fn de(n: bool, sig: u128, q: i32, resto: bool) -> F80 {
        let (m, e) = redondea(sig, q, resto, 64, BIAS);
        F80 { m, se: (n as u16) << 15 | e as u16 }
    }
    fn suma(self, o: F80) -> F80 {
        let (na, nb) = (self.neg(), o.neg());
        match (self.clase(), o.clase()) {
            (Clase::Nan, _) | (_, Clase::Nan) => NAN,
            (Clase::Inf, Clase::Inf) => if na == nb { self } else { NAN },
            (Clase::Inf, _) => self,
            (_, Clase::Inf) => o,
            (Clase::Cero, Clase::Cero) => F80::cero(na && nb),
            (Clase::Cero, Clase::Num(m, q)) => F80::de(nb, m as u128, q, false),
            (Clase::Num(m, q), Clase::Cero) => F80::de(na, m as u128, q, false),
            (Clase::Num(ma, qa), Clase::Num(mb, qb)) => {
                let (x, y) = if (qa, ma) >= (qb, mb) { ((ma, qa, na), (mb, qb, nb)) } else { ((mb, qb, nb), (ma, qa, na)) };
                let d = (x.1 - y.1) as u32;
                let (a, b) = ((x.0 as u128) << 62, (y.0 as u128) << 62);
                let (b, resto) = if d > 126 { (0, true) } else { (b >> d, b & ((1 << d) - 1) != 0) };
                let s = if x.2 == y.2 { a + b } else { a - b - resto as u128 };
                if s == 0 { F80::cero(false) } else { F80::de(x.2, s, x.1 - 62, resto) }
            }
        }
    }
    fn mul(self, o: F80) -> F80 {
        let n = self.neg() != o.neg();
        match (self.clase(), o.clase()) {
            (Clase::Nan, _) | (_, Clase::Nan) | (Clase::Inf, Clase::Cero) | (Clase::Cero, Clase::Inf) => NAN,
            (Clase::Inf, _) | (_, Clase::Inf) => F80::inf(n),
            (Clase::Cero, _) | (_, Clase::Cero) => F80::cero(n),
            (Clase::Num(a, p), Clase::Num(b, q)) => F80::de(n, a as u128 * b as u128, p + q, false),
        }
    }
    fn div(self, o: F80) -> F80 {
        let n = self.neg() != o.neg();
        match (self.clase(), o.clase()) {
            (Clase::Nan, _) | (_, Clase::Nan) | (Clase::Inf, Clase::Inf) | (Clase::Cero, Clase::Cero) => NAN,
            (Clase::Inf, _) | (_, Clase::Cero) => F80::inf(n),
            (Clase::Cero, _) | (_, Clase::Inf) => F80::cero(n),
            (Clase::Num(a, p), Clase::Num(b, q)) => {
                let (x, b) = ((a as u128) << 64, b as u128);
                let r = (x % b) << 32;
                F80::de(n, (x / b) << 32 | r / b, p - q - 96, r % b != 0)
            }
        }
    }
    fn raiz(self) -> F80 {
        match self.clase() {
            Clase::Nan => NAN,
            Clase::Cero => self,
            _ if self.neg() => NAN,
            Clase::Inf => self,
            Clase::Num(m, q) => {
                // Exponente par; la raíz tiene 64 bits.
                let k = 63 + (q & 1 == 0) as i32;
                let n = (m as u128) << k;
                let r = n.isqrt();
                let resto = n - r * r;
                F80::de(false, r << 2 | ((resto > r) as u128) << 1, (q - k) / 2 - 2, resto != 0)
            }
        }
    }
    /// Entero de magnitud redondeada, si cabe en 64 bits.
    fn magnitud(m: u64, q: i32, neg: bool, modo: u8) -> Option<u64> {
        if q > 0 {
            return None;
        }
        let d = (-q) as u32;
        let (ent, frac) = if d > 64 { (0, 1) } else if d == 64 { (0, m as u128) } else { (m >> d, m as u128 & ((1 << d) - 1)) };
        let medio = if d == 0 || d > 64 { 2 } else { 1u128 << (d - 1) };
        let sube = match modo {
            0 => frac > medio || frac == medio && ent & 1 == 1,
            1 => neg && frac != 0,
            2 => !neg && frac != 0,
            _ => false,
        };
        ent.checked_add(sube as u64)
    }
    fn entero(self, modo: u8) -> F80 {
        match self.clase() {
            Clase::Nan => NAN,
            Clase::Num(m, q) => match F80::magnitud(m, q, self.neg(), modo) {
                None => F80::de(self.neg(), m as u128, q, false),
                Some(0) => F80::cero(self.neg()),
                Some(v) => F80::de(self.neg(), v as u128, 0, false),
            },
            _ => self,
        }
    }
    /// Fuera de rango, el entero más negativo.
    fn a_entero(self, modo: u8, w: u8) -> u64 {
        let min = 1u64 << (w - 1);
        let v = match self.clase() {
            Clase::Cero => Some(0),
            Clase::Num(m, q) => F80::magnitud(m, q, self.neg(), modo).filter(|v| *v < min || *v == min && self.neg()),
            _ => None,
        };
        let v = v.unwrap_or(min);
        (if self.neg() { v.wrapping_neg() } else { v }) & crate::ir::masc(w)
    }
    fn escala(self, o: F80) -> F80 {
        let n = self.neg();
        match (self.clase(), o.clase()) {
            (Clase::Nan, _) | (_, Clase::Nan) => NAN,
            (Clase::Inf, Clase::Inf) if o.neg() => NAN,
            (Clase::Cero, Clase::Inf) if !o.neg() => NAN,
            (Clase::Inf | Clase::Cero, _) | (_, Clase::Cero) => self.entero_o_igual(),
            (_, Clase::Inf) => if o.neg() { F80::cero(n) } else { F80::inf(n) },
            (Clase::Num(m, q), Clase::Num(mb, qb)) => {
                let k = F80::magnitud(mb, qb, false, 3).unwrap_or(1 << 20).min(1 << 20) as i32;
                F80::de(n, m as u128, q + if o.neg() { -k } else { k }, false)
            }
        }
    }
    fn resto(self, o: F80) -> F80 {
        match (self.clase(), o.clase()) {
            (Clase::Nan, _) | (_, Clase::Nan) | (Clase::Inf, _) | (_, Clase::Cero) => NAN,
            (Clase::Cero, _) | (_, Clase::Inf) => self.entero_o_igual(),
            (Clase::Num(a, p), Clase::Num(b, q)) => {
                // Con los significandos normalizados, un exponente menor basta para que a < b.
                if p < q {
                    return self.entero_o_igual();
                }
                let (mut r, b, mut d) = (a as u128 % b as u128, b as u128, (p - q) as u32);
                while d > 0 && r != 0 {
                    let k = d.min(64);
                    r = (r << k) % b;
                    d -= k;
                }
                if r == 0 { F80::cero(self.neg()) } else { F80::de(self.neg(), r, q, false) }
            }
        }
    }
    /// El mismo valor, con la codificación normal.
    fn entero_o_igual(self) -> F80 {
        match self.clase() {
            Clase::Num(m, q) => F80::de(self.neg(), m as u128, q, false),
            _ => self,
        }
    }
    fn de_ieee(v: u64, p: u32, w: u32) -> F80 {
        let (n, ne) = (v >> (w - 1) & 1 == 1, w - p);
        let (e, f) = ((v >> (p - 1) & ((1 << ne) - 1)) as i32, v & ((1 << (p - 1)) - 1));
        let bias = (1 << (ne - 1)) - 1;
        match (e, f) {
            (0, 0) => F80::cero(n),
            _ if e == 2 * bias + 1 => if f == 0 { F80::inf(n) } else { NAN },
            (0, f) => F80::de(n, f as u128, 2 - bias - p as i32, false),
            _ => F80::de(n, (f | 1 << (p - 1)) as u128, e - bias - p as i32 + 1, false),
        }
    }
    fn a_ieee(self, p: u32, w: u32) -> u64 {
        let ne = w - p;
        let bias = (1 << (ne - 1)) - 1;
        let s = (self.neg() as u64) << (w - 1);
        let (m, e) = match self.clase() {
            Clase::Nan => return ((1 << ne) - 1) << (p - 1) | 1 << (p - 2),
            Clase::Inf => (0, 2 * bias + 1),
            Clase::Cero => (0, 0),
            Clase::Num(m, q) => redondea(m as u128, q, false, p, bias),
        };
        s | (e as u64) << (p - 1) | m & ((1 << (p - 1)) - 1)
    }
    fn desord(self, o: F80) -> bool {
        self.es_nan() || o.es_nan()
    }
    fn menor(self, o: F80) -> bool {
        let orden = |x: F80| {
            let (k, m) = match x.clase() {
                Clase::Cero | Clase::Nan => return (0, 0),
                Clase::Inf => (i64::MAX >> 1, 0),
                Clase::Num(m, q) => (q as i64 + 100_000, m as i128),
            };
            if x.neg() { (-k, -m) } else { (k, m) }
        };
        !self.desord(o) && orden(self) < orden(o)
    }
}

/// Ejecuta `op`; `parte` elige el significando (0) o el signo y exponente (1) de un resultado de 80 bits.
pub fn opera(op: X, parte: u8, [am, ae, bm, be]: [u64; 4], w: u8) -> u64 {
    let (a, b) = (F80::nuevo(am, ae), F80::nuevo(bm, be));
    let r = match op {
        X::Suma => a.suma(b),
        X::Resta => a.suma(F80 { m: b.m, se: b.se ^ 0x8000 }),
        X::Mul => a.mul(b),
        X::Div => a.div(b),
        X::Raiz => a.raiz(),
        X::Escala => a.escala(b),
        X::Resto => a.resto(b),
        X::Redondeo(m) => a.entero(m),
        X::DeEntero => {
            let v = am as i64;
            if v == 0 { F80::cero(false) } else { F80::de(v < 0, v.unsigned_abs() as u128, 0, false) }
        }
        X::DeF32 => F80::de_ieee(am, 24, 32),
        X::DeF64 => F80::de_ieee(am, 53, 64),
        X::AF32 => return a.a_ieee(24, 32),
        X::AF64 => return a.a_ieee(53, 64),
        X::AEntero(m) => return a.a_entero(m, w),
        X::Igual => return (!a.desord(b) && !a.menor(b) && !b.menor(a)) as u64,
        X::Menor => return a.menor(b) as u64,
        X::Desord => return a.desord(b) as u64,
    };
    if parte == 0 { r.m } else { r.se as u64 }
}
