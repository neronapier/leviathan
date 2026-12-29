//! Paquetes y contenedores de Unreal hechos a mano para las pruebas.
#![allow(dead_code)]

/// Código de Blueprint: los bytes del archivo y lo que ocupan en memoria.
#[derive(Default, Clone)]
pub struct Codigo {
    pub b: Vec<u8>,
    pub m: u32,
}
impl Codigo {
    pub fn op(mut self, c: u8) -> Self { self.b.push(c); self.m += 1; self }
    pub fn n(mut self, x: u32) -> Self { self.b.extend(x.to_le_bytes()); self.m += 4; self }
    pub fn objeto(mut self, i: i32) -> Self { self.b.extend(i.to_le_bytes()); self.m += 8; self }
    /// Propiedad citada por su ruta (4.25 o posterior).
    pub fn prop(mut self, nombre: u32, dueno: i32) -> Self {
        for x in [1, nombre, 0, dueno as u32] { self.b.extend(x.to_le_bytes()) }
        self.m += 8;
        self
    }
    pub fn mas(mut self, x: Codigo) -> Self { self.b.extend(x.b); self.m += x.m; self }
}
pub fn texto(t: &str) -> Vec<u8> {
    [&(t.len() as u32 + 1).to_le_bytes()[..], t.as_bytes(), b"\0"].concat()
}
fn par(o: &mut Vec<u8>, n: usize, i: usize) {
    o.extend((n as u32).to_le_bytes());
    o.extend((i as u32).to_le_bytes());
}
pub struct Exporta {
    pub nombre: u32,
    pub clase: i32,
    pub padre: i32,
    pub fuera: i32,
    pub datos: Vec<u8>,
}
/// Paquete clásico de Unreal 4.27. Importaciones: clase, dueño y nombre.
pub fn paquete(nombres: &[&str], importa: &[(u32, i32, u32)], exporta: &[Exporta]) -> Vec<u8> {
    let cab = 4 * 6 + 4 + 5 + 4 + 8 * 4 + 4;
    let tabla: Vec<u8> = nombres.iter().flat_map(|n| [texto(n), vec![0; 4]].concat()).collect();
    let imp = cab + tabla.len();
    let exp = imp + importa.len() * 28;
    let dep = exp + exporta.len() * 104;
    let mut o = vec![];
    for x in [0x9e2a_83c1u32, -7i32 as u32, 0, 522, 0, 0, dep as u32] { o.extend(x.to_le_bytes()) }
    o.extend(texto("None"));
    // Sin datos del editor.
    o.extend(0x8000_0000u32.to_le_bytes());
    par(&mut o, nombres.len(), cab + 4);
    par(&mut o, 0, 0);
    par(&mut o, exporta.len(), exp + 4);
    par(&mut o, importa.len(), imp + 4);
    o.extend((dep as u32 + 4).to_le_bytes());
    o.resize(cab + 4, 0);
    o.extend(tabla);
    for (clase, fuera, nombre) in importa {
        for x in [0, 0, *clase, 0, *fuera as u32, *nombre, 0] { o.extend(x.to_le_bytes()) }
    }
    let mut pos = dep + 4;
    for e in exporta {
        let i = o.len();
        for x in [e.clase as u32, e.padre as u32, 0, e.fuera as u32, e.nombre, 0, 0] { o.extend(x.to_le_bytes()) }
        o.extend((e.datos.len() as u64).to_le_bytes());
        o.extend((pos as u64).to_le_bytes());
        o.resize(i + 104, 0);
        pos += e.datos.len();
    }
    exporta.iter().for_each(|e| o.extend(&e.datos));
    o.extend(0x9e2a_83c1u32.to_le_bytes());
    o
}
/// Propiedad entera dentro de una función o clase; `marcas` 0x80 la hace parámetro.
pub fn entero(clase: u32, nombre: u32, marcas: u64) -> Vec<u8> {
    let mut o = vec![];
    for x in [clase, 0, nombre, 0, 0, 1, 4] { o.extend(x.to_le_bytes()) }
    o.extend(marcas.to_le_bytes());
    o.extend([0; 2]);
    o.extend([0; 8]);
    o.push(0);
    o
}
/// Parte común de clases y funciones: propiedades vacías, padre, hijas, variables y código.
pub fn estructura(ninguno: u32, padre: i32, hijas: &[i32], props: &[Vec<u8>], c: &Codigo) -> Vec<u8> {
    let mut o = vec![];
    for x in [ninguno, 0, 0, padre as u32, hijas.len() as u32] { o.extend(x.to_le_bytes()) }
    hijas.iter().for_each(|h| o.extend(h.to_le_bytes()));
    o.extend((props.len() as u32).to_le_bytes());
    props.iter().for_each(|p| o.extend(p));
    o.extend(c.m.to_le_bytes());
    o.extend((c.b.len() as u32).to_le_bytes());
    o.extend(&c.b);
    o
}
/// Un Blueprint con una variable y una función: `while (veces < 10) { veces = veces + 1; }`.
pub fn blueprint() -> Vec<u8> {
    const N: [&str; 14] = ["None", "/Game/Puerta", "Puerta_C", "Abrir", "BlueprintGeneratedClass", "Function", "Class", "IntProperty", "veces", "Actor", "KismetMathLibrary", "Less_IntInt", "Add_IntInt", "paso"];
    let importa = [(6, 0, 4), (6, 0, 5), (6, 0, 9), (6, 0, 10), (5, -4, 11), (5, -4, 12)];
    let veces = || Codigo::default().op(0x01).prop(8, 1);
    let llama = |f: i32, k: u32| Codigo::default().op(0x68).objeto(f).mas(veces()).op(0x1d).n(k).op(0x16);
    let pon = |v: Codigo| Codigo::default().op(0x0f).prop(8, 1).mas(veces()).mas(v);
    let cero = pon(Codigo::default().op(0x25));
    let sube = pon(llama(-6, 1));
    let vuelta = cero.m;
    let menor = llama(-5, 10);
    let fin = vuelta + 5 + menor.m + sube.m + 5;
    let c = cero.op(0x07).n(fin).mas(menor).mas(sube).op(0x06).n(vuelta).op(0x04).op(0x0b).op(0x53);
    let mut f = estructura(0, 0, &[], &[entero(7, 13, 0x80)], &c);
    f.extend([0x00, 0, 0, 0x0c]);
    f.extend([0; 8]);
    let mut k = estructura(0, -3, &[2], &[entero(7, 8, 0)], &Codigo::default());
    k.extend([0; 40]);
    paquete(&N, &importa, &[
        Exporta { nombre: 2, clase: -1, padre: -3, fuera: 0, datos: k },
        Exporta { nombre: 3, clase: -2, padre: 0, fuera: 1, datos: f },
    ])
}
/// Índice IoStore de la versión 5 y sus datos: clase del trozo, ruta y contenido.
pub fn iostore(v: &[(u8, &str, &[u8], Option<usize>)], marcas: u8) -> (Vec<u8>, Vec<u8>) {
    const BLOQUE: usize = 65536;
    let (mut ids, mut donde, mut bloques, mut ucas) = (vec![], vec![], vec![], vec![]);
    let le = |x: usize, n: usize| x.to_le_bytes()[..n].to_vec();
    let be = |x: usize| x.to_be_bytes()[3..].to_vec();
    for (i, (clase, _, d, largo)) in v.iter().enumerate() {
        ids.extend((i as u64 + 1).to_le_bytes());
        ids.extend([0, 0, 0, *clase]);
        let n = largo.unwrap_or(d.len());
        assert!(n <= BLOQUE);
        donde.extend([be(i * BLOQUE), be(n)].concat());
        bloques.extend([le(ucas.len(), 5), le(d.len(), 3), le(n, 3), vec![largo.is_some() as u8]].concat());
        ucas.extend(*d);
        ucas.resize(ucas.len().next_multiple_of(16), 0);
    }
    // Una sola carpeta con todos los archivos.
    const NADA: u32 = u32::MAX;
    let mut dir = texto("../../../");
    for x in [1, NADA, NADA, NADA, 0, v.len() as u32] { dir.extend(x.to_le_bytes()) }
    for i in 0..v.len() as u32 {
        for x in [i, if i as usize + 1 < v.len() { i + 1 } else { NADA }, i] { dir.extend(x.to_le_bytes()) }
    }
    dir.extend((v.len() as u32).to_le_bytes());
    v.iter().for_each(|x| dir.extend(texto(x.1)));
    let mut o = b"-==--==--==--==-\x05\0\0\0".to_vec();
    for x in [144, v.len(), v.len(), 12, 1, 32, BLOQUE, dir.len(), 1] { o.extend((x as u32).to_le_bytes()) }
    o.extend([0; 24]);
    o.extend([marcas | 8, 0, 0, 0, 0, 0, 0, 0]);
    o.extend(u64::MAX.to_le_bytes());
    o.resize(144, 0);
    o.extend([ids, donde, bloques].concat());
    let i = o.len();
    o.extend(b"Oodle");
    o.resize(i + 32, 0);
    o.extend(dir);
    (o, ucas)
}
/// Contenido del contenedor global: nombre, número y dueño de lo que define el motor.
pub fn guiones(v: &[(&str, u64, u64)]) -> Vec<u8> {
    let mut o = vec![];
    o.extend((v.len() as u32).to_le_bytes());
    o.extend((v.iter().map(|x| x.0.len()).sum::<usize>() as u32).to_le_bytes());
    o.extend([0; 8]);
    v.iter().for_each(|_| o.extend([0; 8]));
    v.iter().for_each(|x| o.extend((x.0.len() as u16).to_be_bytes()));
    v.iter().for_each(|x| o.extend(x.0.as_bytes()));
    o.extend((v.len() as u32).to_le_bytes());
    for (i, x) in v.iter().enumerate() {
        o.extend([(i as u32).to_le_bytes(), [0; 4]].concat());
        for n in [x.1, x.2, 0] { o.extend(n.to_le_bytes()) }
    }
    o
}
