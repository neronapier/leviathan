//! Ensamblados pequeños armados a mano para multiplicar el trabajo o la memoria: ciclos, tablas solapadas, tipos que se
//! contienen a sí mismos, expresiones y regiones muy hondas. No necesitan el SDK. Cada caso ha de acabar con un error
//! claro o con una salida proporcionada, sin `panic`, y deprisa.
use std::time::{Duration, Instant};

const TIPOREF: usize = 1;
const TIPO: usize = 2;
const CAMPO: usize = 4;
const METODO: usize = 6;
const INTERFAZ: usize = 9;
const MIEMBRO: usize = 0x0A;
const FIRMA: usize = 0x11;
const TIPOSPEC: usize = 0x1B;
const ANIDADO: usize = 0x29;
const GENERICO: usize = 0x2A;
const RESTRICCION: usize = 0x2C;

/// Columna: ancho fijo, índice a un montón, fila de una tabla o índice codificado.
#[derive(Clone, Copy)]
enum Col {
    F(usize),
    M,
    T(usize),
    C(u32, &'static [usize]),
}
const TDR: Col = Col::C(2, &[TIPO, TIPOREF, TIPOSPEC]);

fn columnas(t: usize) -> Vec<Col> {
    use Col::*;
    match t {
        0 => vec![F(2), M, M, M, M],
        TIPOREF => vec![C(2, &[0, 0x1A, 0x23, TIPOREF]), M, M],
        TIPO => vec![F(4), M, M, TDR, T(CAMPO), T(METODO)],
        CAMPO => vec![F(2), M, M],
        METODO => vec![F(4), F(2), F(2), M, M, T(8)],
        INTERFAZ => vec![T(TIPO), TDR],
        MIEMBRO => vec![C(3, &[TIPO, TIPOREF, 0x1A, METODO, TIPOSPEC]), M, M],
        FIRMA | TIPOSPEC => vec![M],
        0x20 => vec![F(4), F(2), F(2), F(2), F(2), F(4), M, M, M],
        0x23 => vec![F(2), F(2), F(2), F(2), F(4), M, M, M, M],
        ANIDADO => vec![T(TIPO), T(TIPO)],
        GENERICO => vec![F(2), F(2), C(1, &[TIPO, METODO]), M],
        RESTRICCION => vec![T(GENERICO), TDR],
        _ => unreachable!(),
    }
}

struct Armador {
    textos: Vec<u8>,
    blobs: Vec<u8>,
    filas: Vec<Vec<Vec<u32>>>,
    codigo: Vec<u8>,
}

const RVA: u32 = 0x2000;

impl Armador {
    /// Módulo con `System.Object` (TypeRef 1), `<Module>` y la clase `Bomba` (TypeDef 2), aún sin métodos.
    fn nuevo() -> Armador {
        let mut a = Armador { textos: vec![0], blobs: vec![0], filas: vec![vec![]; 64], codigo: vec![] };
        let (m, s, o) = (a.texto("bomba.dll"), a.texto("System"), a.texto("Object"));
        a.fila(0, vec![0, m, 0, 0, 0]);
        let r = a.texto("System.Runtime");
        a.fila(0x23, vec![10, 0, 0, 0, 0, 0, r, 0, 0]);
        let b = a.texto("bomba");
        a.fila(0x20, vec![0, 1, 0, 0, 0, 0, 0, b, 0]);
        a.fila(TIPOREF, vec![1 << 2 | 2, o, s]);
        let n = a.texto("<Module>");
        a.fila(TIPO, vec![0, n, 0, 0, 1, 1]);
        a.tipo("Bomba", 0x100001, 1 << 2 | 1);
        a
    }
    fn texto(&mut self, s: &str) -> u32 {
        let p = self.textos.len() as u32;
        self.textos.extend(s.as_bytes());
        self.textos.push(0);
        p
    }
    fn blob(&mut self, b: &[u8]) -> u32 {
        let p = self.blobs.len() as u32;
        self.blobs.extend(comprimido(b.len() as u32));
        self.blobs.extend(b);
        p
    }
    fn fila(&mut self, t: usize, f: Vec<u32>) -> u32 {
        self.filas[t].push(f);
        self.filas[t].len() as u32
    }
    /// Tipo cuyos campos y métodos son los que se añadan después.
    fn tipo(&mut self, n: &str, banderas: u32, base: u32) -> u32 {
        let n = self.texto(n);
        let (c, m) = (self.filas[CAMPO].len() as u32 + 1, self.filas[METODO].len() as u32 + 1);
        self.fila(TIPO, vec![banderas, n, 0, base, c, m])
    }
    /// Método estático; `firma` completa y `il` sin cabecera.
    fn metodo(&mut self, n: &str, firma: &[u8], il: &[u8]) -> u32 {
        self.metodo_con(n, firma, il, 0, &[])
    }
    fn metodo_con(&mut self, n: &str, firma: &[u8], il: &[u8], locales: u32, clausulas: &[[u32; 6]]) -> u32 {
        let (n, f) = (self.texto(n), self.blob(firma));
        self.codigo.resize(self.codigo.len().next_multiple_of(4), 0);
        let rva = RVA + 72 + self.codigo.len() as u32;
        let banderas: u16 = 0x3013 | if clausulas.is_empty() { 0 } else { 8 };
        self.codigo.extend(banderas.to_le_bytes());
        self.codigo.extend(60000u16.to_le_bytes());
        self.codigo.extend((il.len() as u32).to_le_bytes());
        self.codigo.extend(locales.to_le_bytes());
        self.codigo.extend(il);
        if !clausulas.is_empty() {
            self.codigo.resize(self.codigo.len().next_multiple_of(4), 0);
            self.codigo.extend(((clausulas.len() as u32 * 24 + 4) << 8 | 0x41).to_le_bytes());
            clausulas.iter().flatten().for_each(|v| self.codigo.extend(v.to_le_bytes()));
        }
        self.fila(METODO, vec![rva, 0, 0x16, n, f, 1])
    }
    fn terminar(self) -> Vec<u8> {
        let mut tab = vec![0, 0, 0, 0, 2, 0, 7, 1];
        let validas = self.filas.iter().enumerate().filter(|x| !x.1.is_empty()).fold(0u64, |a, x| a | 1 << x.0);
        tab.extend(validas.to_le_bytes());
        tab.extend([0; 8]);
        self.filas.iter().filter(|f| !f.is_empty()).for_each(|f| tab.extend((f.len() as u32).to_le_bytes()));
        for (t, fs) in self.filas.iter().enumerate().filter(|x| !x.1.is_empty()) {
            let anchos: Vec<usize> = columnas(t).iter().map(|c| match c {
                Col::F(n) => *n,
                Col::M => 4,
                Col::T(x) => if self.filas[*x].len() > 0xffff { 4 } else { 2 },
                Col::C(b, ts) => if ts.iter().any(|x| self.filas[*x].len() << b > 0xffff) { 4 } else { 2 },
            }).collect();
            for f in fs {
                assert_eq!(f.len(), anchos.len());
                f.iter().zip(&anchos).for_each(|(v, n)| tab.extend(&v.to_le_bytes()[..*n]));
            }
        }
        let mut meta = b"BSJB\x01\0\x01\0\0\0\0\0\x0c\0\0\0v4.0.30319\0\0\0\0\x04\0".to_vec();
        let flujos: [(&[u8], &[u8]); 4] = [(b"#~\0\0", &tab), (b"#Strings\0\0\0\0", &self.textos), (b"#Blob\0\0\0", &self.blobs), (b"#GUID\0\0\0", &[0; 16])];
        let mut pos = meta.len() + flujos.iter().map(|f| 8 + f.0.len()).sum::<usize>();
        for (n, d) in &flujos {
            meta.extend((pos as u32).to_le_bytes());
            meta.extend((d.len() as u32).to_le_bytes());
            meta.extend(*n);
            pos += d.len().next_multiple_of(4);
        }
        for (_, d) in &flujos {
            meta.extend(*d);
            meta.resize(meta.len().next_multiple_of(4), 0);
        }
        let rva_meta = (RVA + 72 + self.codigo.len() as u32).next_multiple_of(4);
        let mut sec = vec![0u8; 72];
        let mut pon = |p: usize, v: u32| sec[p..p + 4].copy_from_slice(&v.to_le_bytes());
        pon(0, 72);
        pon(4, 5 << 16 | 2);
        pon(8, rva_meta);
        pon(12, meta.len() as u32);
        pon(16, 1);
        sec.extend(&self.codigo);
        sec.resize((rva_meta - RVA) as usize, 0);
        sec.extend(&meta);
        let mut d = vec![0u8; 0x200];
        let mut pon = |p: usize, v: &[u8]| d[p..p + v.len()].copy_from_slice(v);
        pon(0, b"MZ");
        pon(0x3C, &0x80u32.to_le_bytes());
        pon(0x80, b"PE\0\0\x4c\x01\x01\0");
        pon(0x94, &[0xE0, 0, 2, 0x21]);
        pon(0x98, &[0x0B, 1]);
        pon(0x98 + 68, &[3, 0]);
        pon(0x98 + 92, &16u32.to_le_bytes());
        pon(0x98 + 96 + 14 * 8, &RVA.to_le_bytes());
        pon(0x98 + 96 + 14 * 8 + 4, &72u32.to_le_bytes());
        let s = 0x98 + 0xE0;
        pon(s, b".text");
        pon(s + 8, &(sec.len() as u32).to_le_bytes());
        pon(s + 12, &RVA.to_le_bytes());
        pon(s + 16, &(sec.len() as u32).to_le_bytes());
        pon(s + 20, &0x200u32.to_le_bytes());
        d.extend(sec);
        d
    }
}

fn comprimido(n: u32) -> Vec<u8> {
    match n {
        0..0x80 => vec![n as u8],
        0x80..0x4000 => vec![0x80 | (n >> 8) as u8, n as u8],
        _ => (n | 0xC000_0000).to_be_bytes().to_vec(),
    }
}
/// `static int f(int, int)`.
const ENTERO: &[u8] = &[0, 2, 8, 8, 8];
/// `static void f()`.
const NADA: &[u8] = &[0, 0, 1];

fn rep(b: &[u8], n: usize) -> Vec<u8> {
    b.repeat(n)
}
fn salto(op: u8, d: i32) -> Vec<u8> {
    [&[op][..], &d.to_le_bytes()].concat()
}

/// Ejecuta el motor y comprueba tiempo y tamaño de la salida. Devuelve los `.cs` juntos y las notas, o el error.
fn probar(que: &str, d: Vec<u8>) -> Result<(String, Vec<String>), String> {
    // Un solo caso, para depurar.
    if std::env::var("CASO").is_ok_and(|c| c != que) {
        return Err("omitido".into());
    }
    let t = Instant::now();
    let r = lev_dotnet::decompilar(&d);
    let t = t.elapsed();
    let sale = r.as_ref().map_or(0, |s| s.archivos.iter().map(|a| a.texto.len()).sum::<usize>());
    println!("{que}: {} bytes, {t:.2?}, {sale} bytes de salida, {}", d.len(), r.as_ref().map_or_else(|e| e.clone(), |s| s.notas.iter().map(|n| n.chars().take(150).collect::<String>()).collect::<Vec<_>>().join(" | ").chars().take(300).collect()));
    if let (Ok(s), Some(p)) = (&r, std::env::var_os("LEVIATHAN_GUARDAR")) {
        s.archivos.iter().for_each(|a| std::fs::write(std::path::Path::new(&p).join(format!("{que}-{}", a.ruta.replace('/', "_"))), &a.texto).unwrap());
    }
    assert!(!r.as_ref().is_err_and(|e| e.contains("interno")), "{que}: {r:?}");
    assert!(t < Duration::from_secs(20), "{que}: demasiado lento, {t:?}");
    assert!(sale < 64 << 20, "{que}: salida desmedida, {sale} bytes");
    r.map(|s| (s.archivos.into_iter().map(|a| a.texto).collect(), s.notas))
}

#[test]
fn el_armador_sirve() {
    let mut a = Armador::nuevo();
    a.metodo("Suma", ENTERO, &[2, 3, 0x58, 0x2A]);
    let (s, _) = probar("sana", a.terminar()).unwrap();
    assert!(s.contains("int Suma(int") && s.contains(" + "), "{s}");
}

#[test]
fn tipos_que_se_contienen() {
    // TypeSpec 1 = List<TypeSpec 1, TypeSpec 1…>: 2^60 nodos si se desarrolla.
    let mut a = Armador::nuevo();
    let uno = [&[0x15, 0x12, 1 << 2 | 1, 4][..], &rep(&[0x12, 1 << 2 | 2], 4)].concat();
    let b = a.blob(&uno);
    a.fila(TIPOSPEC, vec![b]);
    a.metodo("F", &[0, 1, 1, 0x12, 1 << 2 | 2], &[0x2A]);
    let n = a.texto("campo");
    let b = a.blob(&[6, 0x12, 1 << 2 | 2]);
    a.fila(CAMPO, vec![0x16, n, b]);
    let _ = probar("typespec cíclico", a.terminar());
    // Cadena de TypeSpec: cada uno dobla al siguiente.
    let mut a = Armador::nuevo();
    for i in 1..=50u32 {
        let t = [&[0x12][..], &comprimido((i % 50 + 1) << 2 | 2)].concat();
        let b = a.blob(&[&[0x15, 0x12, 1 << 2 | 1, 2][..], &t, &t].concat());
        a.fila(TIPOSPEC, vec![b]);
    }
    a.metodo("F", &[0, 1, 1, 0x12, 1 << 2 | 2], &[0x2A]);
    let _ = probar("typespec que dobla", a.terminar());
}

#[test]
fn herencia_en_circulo() {
    let mut a = Armador::nuevo();
    for i in 0..200u32 {
        a.tipo(&format!("C{i}"), 0x100001, (3 + (i + 1) % 200) << 2);
        a.metodo("ToString", &[0x20, 0, 0x0E], &[0x14, 0x2A]);
        a.metodo("Finalize", &[0x20, 0, 1], &[0x2A]);
    }
    let _ = probar("clases en círculo", a.terminar());
    // I<T> : I<I<T>>, I<I<I<T>>>: se expande sin fin al recorrer sus interfaces.
    let mut a = Armador::nuevo();
    let i = a.tipo("I", 0xA1, 0);
    let t = a.texto("T");
    a.fila(GENERICO, vec![0, 0, i << 1, t]);
    let dentro = |x: &[u8]| [&[0x15, 0x12][..], &comprimido(i << 2), &[1], x].concat();
    let (d2, d3) = (dentro(&dentro(&[0x13, 0])), dentro(&dentro(&dentro(&[0x13, 0]))));
    for x in [d2, d3] {
        let b = a.blob(&x);
        let s = a.fila(TIPOSPEC, vec![b]);
        a.fila(INTERFAZ, vec![i, s << 2 | 2]);
    }
    a.metodo("M", &[0x20, 0, 1], &[0x2A]);
    let k = a.tipo("K", 0x100001, 1 << 2 | 1);
    let b = a.blob(&dentro(&[8]));
    let s = a.fila(TIPOSPEC, vec![b]);
    a.fila(INTERFAZ, vec![k, s << 2 | 2]);
    a.metodo("M", &[0x20, 0, 1], &[0x2A]);
    let l = a.blob(&[&[7, 2][..], &dentro(&[8]), &[0x12], &comprimido(k << 2)].concat());
    let l = a.fila(FIRMA, vec![l]);
    a.metodo_con("Usa", NADA, &[7, 0x0A, 6, 0x0B, 0x2A], 0x1100_0000 | l, &[]);
    let _ = probar("interfaz que se expande", a.terminar());
    // Restricciones en círculo: T : U, U : T.
    let mut a = Armador::nuevo();
    let i = a.tipo("G", 0x100001, 1 << 2 | 1);
    for k in 0..2 {
        let t = a.texto(["T", "U"][k as usize]);
        a.fila(GENERICO, vec![k, 0, i << 1, t]);
        let b = a.blob(&[0x13, 1 - k as u8]);
        a.fila(TIPOSPEC, vec![b]);
        a.fila(RESTRICCION, vec![k + 1, (k + 1) << 2 | 2]);
    }
    a.metodo("F", &[0, 2, 0x13, 1, 0x13, 0, 0x13, 1], &[2, 0x8C, 1, 0, 0, 0x1B, 0xA5, 2, 0, 0, 0x1B, 0x2A]);
    let _ = probar("restricciones en círculo", a.terminar());
}

#[test]
fn tablas_solapadas() {
    // La mitad de los tipos dice tener todos los métodos.
    let mut a = Armador::nuevo();
    for i in 0..20_000 {
        a.metodo(&format!("M{i}"), ENTERO, &[2, 3, 0x58, 0x2A]);
    }
    for i in 0..20_000 {
        let n = a.texto(&format!("T{i}"));
        a.fila(TIPO, vec![0x100001, n, 0, 1 << 2 | 1, 1, if i % 2 == 0 { 1 } else { 20_001 }]);
    }
    let _ = probar("tipos con todos los métodos", a.terminar());
    // Todos los métodos comparten un cuerpo grande, o una firma, o un nombre.
    let mut a = Armador::nuevo();
    a.metodo("M", ENTERO, &[&rep(&[2, 3, 0x58, 0x10, 0], 40_000)[..], &[2, 0x2A]].concat());
    for i in 0..20_000 {
        let mut f = a.filas[METODO][0].clone();
        f[3] = a.texto(&format!("M{i}"));
        a.fila(METODO, f);
    }
    let _ = probar("cuerpo compartido", a.terminar());
    let mut a = Armador::nuevo();
    a.metodo("M", &[&[0][..], &comprimido(15_000), &[1], &rep(&[0x1D, 8], 15_000)].concat(), &[0x2A]);
    for i in 0..20_000 {
        let mut f = a.filas[METODO][0].clone();
        f[3] = a.texto(&format!("M{i}"));
        a.fila(METODO, f);
    }
    let _ = probar("firma compartida", a.terminar());
    let mut a = Armador::nuevo();
    let n = a.texto(&"x".repeat(4000));
    for _ in 0..40_000 {
        a.fila(TIPO, vec![0x100001, n, n, 1 << 2 | 1, 1, 1]);
    }
    let _ = probar("nombre compartido", a.terminar());
}

#[test]
fn anidamiento() {
    // TypeRef dentro de TypeRef, en cadena y en círculo.
    let mut a = Armador::nuevo();
    let n = a.texto("R");
    for i in 0..60_000u32 {
        a.fila(TIPOREF, vec![if i % 1000 == 999 { (i + 2) << 2 | 3 } else { (i + 3) << 2 | 3 }, n, 0]);
    }
    let _ = probar("typeref en cadena", a.terminar());
    let mut a = Armador::nuevo();
    let n = a.texto("R");
    for i in 0..60_000u32 {
        a.fila(TIPOREF, vec![(i + 1) << 2 | 3, n, 0]);
    }
    let _ = probar("typeref en cadena inversa", a.terminar());
    let mut a = Armador::nuevo();
    for i in 0..5000u32 {
        let t = a.tipo(&format!("N{i}"), 0x100002, 1 << 2 | 1);
        a.fila(ANIDADO, vec![t, t - 1]);
    }
    let _ = probar("tipos anidados", a.terminar());
}

#[test]
fn expresiones_hondas() {
    for (que, il) in [
        ("negaciones", [&[2][..], &rep(&[0x65], 200_000), &[0x2A]].concat()),
        ("duplicar y sumar", [&[2][..], &rep(&[0x25, 0x58], 50_000), &[0x2A]].concat()),
        ("suma por la derecha", [rep(&[2], 50_000), rep(&[0x58], 49_999), vec![0x2A]].concat()),
        ("asignaciones", [&rep(&[2, 3, 0x58, 0x10, 0, 3, 2, 0x5A, 0x10, 1], 50_000)[..], &[2, 0x2A]].concat()),
        ("pila sin usar", [&rep(&[2], 60_000)[..], &[0x2A]].concat()),
        ("dup y starg", [&[2][..], &rep(&[0x25, 0x10, 0, 0x25, 0x10, 1, 2, 0x58], 30_000), &[0x2A]].concat()),
    ] {
        let mut a = Armador::nuevo();
        a.metodo("F", ENTERO, &il);
        let _ = probar(que, a.terminar());
    }
}

#[test]
fn flujos_hondos() {
    const N: usize = 20_000;
    // `if` seguidos, anidados hacia el final, bucles anidados, saltos cruzados y un `switch` enorme.
    let seguidos = [rep(&[2, 0x2C, 5, 3, 0x17, 0x58, 0x10, 1], N), vec![2, 0x2A]].concat();
    let mut anidados = Vec::new();
    for i in 0..N {
        anidados.push(2);
        anidados.extend(salto(0x39, ((N - i - 1) * 6 + 4) as i32));
    }
    anidados.extend([3, 0x10, 0, 0, 2, 0x2A]);
    let mut bucles = rep(&[3, 0x17, 0x59, 0x10, 1], 2000);
    for i in 0..2000i32 {
        bucles.push(2);
        // Desde el salto i se vuelve a la cabecera 1999 - i: bucles uno dentro de otro.
        bucles.extend(salto(0x3A, (1999 - i) * 5 - (10_000 + (i + 1) * 6)));
    }
    bucles.extend([2, 0x2A]);
    // Cada bloque salta a otro sin orden: flujo irreducible.
    let mut cruzados = Vec::new();
    let bloques = 5000i64;
    for i in 0..bloques {
        cruzados.push(2 + (i % 2) as u8);
        let a = (i * 7919 + 13) % bloques;
        cruzados.extend(salto(0x3A, ((a - i - 1) * 6) as i32));
    }
    cruzados.extend([2, 0x2A]);
    let n = 50_000u32;
    let mut cambio = [&[2, 0x45][..], &n.to_le_bytes()].concat();
    (0..n).for_each(|i| cambio.extend((i * 2).to_le_bytes()));
    cambio.extend(rep(&[2, 0x2A], n as usize + 1));
    // Muchos valores en la pila a través de muchos saltos.
    let cruce = [rep(&[2], 2000), rep(&[3, 0x2D, 0], 5000), rep(&[0x26], 1999), vec![0x2A]].concat();
    for (que, il) in [("if seguidos", seguidos), ("if anidados", anidados), ("bucles anidados", bucles), ("saltos cruzados", cruzados), ("switch enorme", cambio), ("pila entre bloques", cruce)] {
        let mut a = Armador::nuevo();
        a.metodo("F", ENTERO, &il);
        let _ = probar(que, a.terminar());
    }
}

#[test]
fn regiones_hondas() {
    for (que, n) in [("try anidados", 1000u32), ("try anidados, demasiados", 30_000)] {
        // n nop, `leave` al final y n manejadores `endfinally`.
        let mut il = rep(&[0], n as usize);
        il.extend(salto(0xDD, n as i32));
        il.extend(rep(&[0xDC], n as usize));
        il.push(0x2A);
        let c: Vec<[u32; 6]> = (0..n).map(|i| [2, n - 1 - i, 1 + i + 5 + i, n + 5 + i, 1, 0]).collect();
        let mut a = Armador::nuevo();
        a.metodo_con("F", NADA, &il, 0, &c);
        let _ = probar(que, a.terminar());
    }
}
