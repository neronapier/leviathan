//! Paquetes de Unreal (.uasset, .umap): nombres, importaciones y exportaciones, en su forma clásica y en la de IoStore.
use super::iostore::{Guiones, nombres, numerado, texto};
use crate::util::*;
use std::collections::HashMap;

pub const MARCA: u32 = 0x9e2a_83c1;

/// Versiones del formato. Los juegos terminados suelen no guardarlas y hay que probar las posibles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Version {
    pub ue4: u32,
    pub ue5: u32,
    /// La dice el archivo, o se ha supuesto.
    pub segura: bool,
}
#[derive(Clone, Debug, Default)]
pub struct Importa {
    /// `Función`, sin su dueño.
    pub nombre: String,
    /// Dónde está: `/Script/Engine.KismetMathLibrary`.
    pub dueno: String,
    pub clase: String,
}
#[derive(Clone, Debug, Default)]
pub struct Exporta {
    pub nombre: String,
    /// Referencias: positiva, una exportación; negativa, una importación; 0, nada.
    pub clase: i32,
    pub padre: i32,
    pub fuera: i32,
    pub pos: usize,
    pub largo: usize,
}
pub struct Paquete<'a> {
    pub nombre: String,
    pub b: &'a [u8],
    pub nombres: Vec<String>,
    pub importa: Vec<Importa>,
    pub exporta: Vec<Exporta>,
    pub version: Version,
    /// Preparado para jugar: sin los datos del editor.
    pub cocinado: bool,
    /// Las propiedades van sin nombre ni tipo; solo las entiende el ejecutable del juego.
    pub sin_esquema: bool,
    /// Fichas de los datos grandes: posición, largo y marcas.
    pub masivos: Vec<(u64, u64, u32)>,
}
/// Banderas del paquete.
const COCINADO: u32 = 0x200;
const SIN_ESQUEMA: u32 = 0x2000;
const SIN_EDITOR: u32 = 0x8000_0000;

impl Paquete<'_> {
    /// Nombre de una referencia, sin su dueño.
    pub fn nombre_de(&self, i: i32) -> &str {
        match i {
            0 => "",
            1.. => self.exporta.get(i as usize - 1).map_or("?", |e| &e.nombre),
            _ => self.importa.get(i.unsigned_abs() as usize - 1).map_or("?", |e| &e.nombre),
        }
    }
    /// Nombre de su clase.
    pub fn clase_de(&self, i: i32) -> &str {
        match i {
            0 => "",
            1.. => self.exporta.get(i as usize - 1).map_or("?", |e| if e.clase == 0 { "Class" } else { self.nombre_de(e.clase) }),
            _ => self.importa.get(i.unsigned_abs() as usize - 1).map_or("?", |e| &e.clase),
        }
    }
    /// Quién la contiene, en una palabra.
    pub fn dueno_de(&self, i: i32) -> &str {
        match i {
            0 => "",
            1.. => self.exporta.get(i as usize - 1).map_or("", |e| self.nombre_de(e.fuera)),
            _ => self.importa.get(i.unsigned_abs() as usize - 1).map_or("", |e| e.dueno.rsplit(['/', '.', ':']).next().unwrap_or("")),
        }
    }
    /// Ruta completa de una referencia a algo de fuera.
    pub fn ruta_de(&self, i: i32) -> String {
        match i {
            0 => String::new(),
            1.. => self.nombre_de(i).into(),
            _ => self.importa.get(i.unsigned_abs() as usize - 1).map_or("?".into(), |e| if e.dueno.is_empty() { e.nombre.clone() } else { format!("{}.{}", e.dueno, e.nombre) }),
        }
    }
    pub fn vale(&self, i: i32) -> bool {
        match i { 0 => true, 1.. => i as usize <= self.exporta.len(), _ => i.unsigned_abs() as usize <= self.importa.len() }
    }
    pub fn datos(&self, e: &Exporta) -> &[u8] {
        tramo(self.b, e.pos, e.largo).unwrap_or_default()
    }
    /// Nombre citado por su número en la tabla.
    pub fn nombre_en(&self, l: &mut Lector) -> Res<String> {
        let (i, k) = (l.u32()?, l.u32()?);
        self.nombres.get(i as usize).map(|n| numerado(n, k)).ok_or_else(|| "nombre inexistente".into())
    }
}

/// Paquete clásico; `b` es el .uasset seguido de su .uexp.
pub fn clasico<'a>(b: &'a [u8], nombre: &str) -> Res<Paquete<'a>> {
    let mut l = Lector::nuevo(b, false);
    if l.u32()? != MARCA {
        return Err("no es un paquete".into());
    }
    let forma = l.i32()?;
    if !(-9..=-2).contains(&forma) {
        return Err(format!("paquete de formato {forma} sin soporte"));
    }
    if forma != -4 {
        l.i32()?;
    }
    let ue4 = l.u32()?;
    let ue5 = if forma <= -8 { l.u32()? } else { 0 };
    l.i32()?;
    let posibles: &[(u32, u32)] = match (ue4, ue5, forma) {
        (0, 0, -9) => &[(522, 1017), (522, 1018), (522, 1016)],
        (0, 0, -8) => &[(522, 1009), (522, 1008), (522, 1004), (522, 1012), (522, 1013)],
        (0, 0, _) => &[(522, 0), (518, 0), (516, 0), (510, 0), (504, 0)],
        _ => &[(ue4, ue5)],
    };
    let mut fallo = String::new();
    for v in posibles {
        match resumen(b, l.i, forma, Version { ue4: v.0, ue5: v.1, segura: ue4 != 0 }, nombre) {
            Ok(p) => return Ok(p),
            Err(e) => fallo = e,
        }
    }
    Err(fallo)
}
fn resumen<'a>(b: &'a [u8], i: usize, forma: i32, v: Version, nombre: &str) -> Res<Paquete<'a>> {
    let mut l = Lector::nuevo(b, false);
    l.i = i;
    if v.ue4 < 459 {
        return Err(format!("paquete de una versión de Unreal demasiado antigua ({})", v.ue4));
    }
    if v.ue5 >= 1016 {
        l.bytes(24)?;
    }
    // Versiones propias de cada módulo: número o identificador, según la forma.
    let ancho = match forma { ..=-6 => 20, -5..=-3 => 24, _ => 8 };
    let n = l.cuenta(ancho.min(20))?;
    for _ in 0..n {
        if ancho == 24 {
            l.bytes(20)?;
            texto(&mut l)?;
        } else {
            l.bytes(ancho)?;
        }
    }
    if v.ue5 < 1016 {
        l.i32()?;
    }
    texto(&mut l)?;
    let marcas = l.u32()?;
    let par = |l: &mut Lector| -> Res<(usize, usize)> { Ok((us(l.i32()?)?, us(l.i32()?)?)) };
    let nom = par(&mut l)?;
    if v.ue5 >= 1008 {
        par(&mut l)?;
    }
    if marcas & SIN_EDITOR == 0 && v.ue4 >= 516 {
        texto(&mut l)?;
    }
    par(&mut l)?;
    let (exp, imp) = (par(&mut l)?, par(&mut l)?);
    if v.ue5 >= 1015 {
        par(&mut l)?;
        par(&mut l)?;
    }
    if v.ue5 >= 1014 {
        l.i32()?;
    }
    let dep = us(l.i32()?)?;
    let mut p = Paquete { nombre: nombre.into(), b, nombres: vec![], importa: vec![], exporta: vec![], version: v, cocinado: marcas & (COCINADO | SIN_EDITOR) != 0, sin_esquema: marcas & SIN_ESQUEMA != 0, masivos: vec![] };
    l.i = nom.1;
    if nom.0 > b.len() / 5 || exp.0 > b.len() / 60 || imp.0 > b.len() / 28 {
        return Err("cuenta imposible".into());
    }
    for _ in 0..nom.0 {
        p.nombres.push(texto(&mut l)?);
        if v.ue4 >= 504 {
            l.u32()?;
        }
    }
    // Importaciones: el tamaño de cada una sale de la distancia a la tabla siguiente.
    let ancho = 28 + if marcas & SIN_EDITOR == 0 && v.ue4 >= 520 { 8 } else { 0 } + if v.ue5 >= 1003 { 4 } else { 0 };
    let mut crudas = vec![];
    for k in 0..imp.0 {
        l.i = imp.1.checked_add(k * ancho).ok_or("posición imposible")?;
        p.nombre_en(&mut l)?;
        crudas.push((p.nombre_en(&mut l)?, l.i32()?, p.nombre_en(&mut l)?));
    }
    let mut letras = 0;
    for (clase, fuera, nombre) in &crudas {
        // Los dueños se enlazan hasta el paquete; un archivo dañado podría hacer un círculo.
        let (mut partes, mut i) = (vec![], *fuera);
        while i < 0 && partes.len() < 16 {
            let Some(x) = crudas.get(i.unsigned_abs() as usize - 1) else { return Err("importación inexistente".into()) };
            partes.push(&*x.2);
            i = x.1;
        }
        partes.reverse();
        let dueno = partes.join(".");
        letras += dueno.len();
        if letras > 256 << 20 {
            return Err("importaciones imposibles".into());
        }
        p.importa.push(Importa { nombre: nombre.clone(), dueno, clase: clase.clone() });
    }
    let ancho = if exp.0 == 0 { 0 } else { dep.checked_sub(exp.1).ok_or("tablas en otro orden")? / exp.0 };
    if exp.0 > 0 && !(60..=200).contains(&ancho) {
        return Err("tabla de exportaciones imposible".into());
    }
    let mut suma = 0;
    for k in 0..exp.0 {
        l.i = exp.1.checked_add(k * ancho).ok_or("posición imposible")?;
        let (clase, padre) = (l.i32()?, l.i32()?);
        if v.ue4 >= 508 {
            l.i32()?;
        }
        let fuera = l.i32()?;
        let nombre = p.nombre_en(&mut l)?;
        l.u32()?;
        let (largo, pos) = if v.ue4 >= 511 { (us(l.i64()?)?, us(l.i64()?)?) } else { par(&mut l)? };
        tramo(b, pos, largo)?;
        suma += largo;
        p.exporta.push(Exporta { nombre, clase, padre, fuera, pos, largo });
    }
    revisa(p, suma)
}
/// Las exportaciones no se solapan y sus referencias existen: así se descarta una versión mal supuesta.
fn revisa(p: Paquete, suma: usize) -> Res<Paquete> {
    if suma > p.b.len() || p.exporta.iter().any(|e| !p.vale(e.clase) || !p.vale(e.padre) || !p.vale(e.fuera)) {
        return Err("las exportaciones no cuadran".into());
    }
    Ok(p)
}

/// Lo que se sabe de todos los paquetes de un juego, para dar nombre a las referencias entre ellos.
#[derive(Default)]
pub struct Global {
    pub guiones: Guiones,
    /// Por identificador de paquete: su nombre y sus exportaciones públicas (número, nombre, clase, dueño).
    pub paquetes: HashMap<u64, (String, HashMap<u64, Importa>)>,
    /// Paquetes que importa cada uno, según la cabecera del contenedor.
    pub importan: HashMap<u64, Vec<u64>>,
}
/// Paquete de IoStore. Sin `g`, las referencias a otros paquetes quedan sin nombre.
pub fn nuevo<'a>(b: &'a [u8], id: u64, version_indice: u8, g: &Global) -> Res<(Paquete<'a>, HashMap<u64, Importa>)> {
    let mut fallo = String::new();
    // La cabecera creció en 5.3 y en 5.6 y no dice su versión: se prueba primero la de la época del índice.
    for campos in if version_indice >= 6 { [9, 7, 5] } else { [5, 7, 9] } {
        match una_nueva(b, id, campos, g) {
            Ok(p) => return Ok(p),
            Err(e) if fallo.is_empty() => fallo = e,
            Err(_) => {}
        }
    }
    Err(fallo)
}
fn una_nueva<'a>(b: &'a [u8], id: u64, campos: usize, g: &Global) -> Res<(Paquete<'a>, HashMap<u64, Importa>)> {
    let tres = campos > 5;
    let mut l = Lector::nuevo(b, false);
    let versiones = l.u32()? != 0;
    let cab = l.u32()? as usize;
    let nombre = (l.u32()?, l.u32()?);
    let marcas = l.u32()?;
    l.u32()?;
    let mut n = [0usize; 9];
    for x in n.iter_mut().take(campos) {
        *x = us(l.i32()?)?;
    }
    let mut v = Version { ue4: 522, ue5: match campos { 5 => 1009, 7 => 1012, _ => 1017 }, segura: false };
    if versiones {
        l.u32()?;
        v = Version { ue4: l.u32()?, ue5: l.u32()?, segura: true };
        l.i32()?;
        for _ in 0..l.cuenta(20)? {
            l.bytes(20)?;
        }
    }
    let lista = nombres(&mut l)?;
    let [hashes, imp, exp, lotes, dep, _, importados, ..] = n;
    if !(hashes <= imp && imp <= exp && exp <= lotes && lotes <= dep && dep <= cab && cab <= b.len()) || (exp - imp) % 8 != 0 || (lotes - exp) % 72 != 0 || (imp - hashes) % 8 != 0 {
        return Err("cabecera de paquete no reconocida".into());
    }
    let mut p = Paquete { nombre: String::new(), b, nombres: lista, importa: vec![], exporta: vec![], version: v, cocinado: true, sin_esquema: marcas & SIN_ESQUEMA != 0, masivos: vec![] };
    p.nombre = p.nombres.get(nombre.0 as usize & 0x3fff_ffff).map(|n| numerado(n, nombre.1)).ok_or("paquete sin nombre")?;
    // Desde 5.2, entre los nombres y las sumas van las fichas de los datos grandes; las versiones siguientes las alinean.
    let i = l.i;
    let largos = [false, true].into_iter().find_map(|alinea| {
        l.i = i;
        if alinea {
            let k = l.u64().ok().filter(|k| *k < 8)?;
            l.bytes(k as usize).ok()?;
        }
        let n = us(l.u64().ok()? as i64).ok()?;
        (l.i.checked_add(n) == Some(hashes)).then(|| l.bytes(n).ok())?
    });
    for x in largos.unwrap_or_default().as_chunks::<32>().0 {
        let mut y = Lector::nuevo(x, false);
        let pos = y.u64()?;
        y.u64()?;
        p.masivos.push((pos, y.u64()?, y.u32()?));
    }
    let mut nombres_p: Vec<String> = vec![];
    if tres && importados > 0 {
        l.i = importados;
        nombres_p = nombres(&mut l)?;
        for n in &mut nombres_p {
            *n = numerado(n, l.u32()?);
        }
    }
    let u64s = |i: usize, f: usize| -> Res<Vec<u64>> { Ok(tramo(b, i, f - i)?.as_chunks::<8>().0.iter().map(|x| u64::from_le_bytes(*x)).collect()) };
    let (hashes, imps) = (u64s(hashes, imp)?, u64s(imp, exp)?);
    let nadie = vec![];
    let ids = g.importan.get(&id).unwrap_or(&nadie);
    for x in &imps {
        p.importa.push(match x >> 62 {
            1 => guion(&g.guiones, *x),
            2 => {
                let (k, h) = ((x >> 32 & 0x3fff_ffff) as usize, hashes.get(*x as u32 as usize).copied().unwrap_or(0));
                let otro = ids.get(k).and_then(|i| g.paquetes.get(i)).or_else(|| nombres_p.get(k).and_then(|n| g.paquetes.values().find(|p| p.0.eq_ignore_ascii_case(n))));
                match otro {
                    Some((n, m)) => m.get(&h).map_or_else(|| Importa { nombre: format!("{h:016x}"), dueno: n.clone(), clase: "?".into() }, |i| Importa { nombre: i.nombre.clone(), dueno: if i.dueno.is_empty() { n.clone() } else { format!("{n}.{}", i.dueno) }, clase: i.clase.clone() }),
                    None => Importa { nombre: format!("{h:016x}"), dueno: nombres_p.get(k).cloned().unwrap_or("?".into()), clase: "?".into() },
                }
            }
            // Hueco de una importación que este juego no lleva.
            _ => Importa::default(),
        });
    }
    // Cada referencia, como en los paquetes clásicos: las propias del motor se añaden a las importaciones.
    let mut extra: HashMap<u64, i32> = HashMap::new();
    let tope = imps.len();
    let mut publicas = vec![];
    let mut refs = vec![];
    for k in 0..(lotes - exp) / 72 {
        l.i = exp + 72 * k;
        let (pos, largo) = (l.u64()?, l.u64()?);
        let (i, num) = (l.u32()?, l.u32()?);
        let nombre = p.nombres.get(i as usize & 0x3fff_ffff).map(|n| numerado(n, num)).ok_or("nombre inexistente")?;
        let mut r = [0; 3];
        for r in &mut r {
            let x = l.u64()?;
            *r = match x >> 62 {
                0 => i32::try_from(x + 1).map_err(|_| "exportación imposible")?,
                3 => 0,
                _ => match imps.iter().position(|y| *y == x) {
                    Some(i) => -(i as i32) - 1,
                    None => *extra.entry(x).or_insert_with(|| {
                        p.importa.push(if x >> 62 == 1 { guion(&g.guiones, x) } else { Importa { nombre: "?".into(), ..Default::default() } });
                        -(p.importa.len() as i32)
                    }),
                },
            };
        }
        l.u64()?;
        publicas.push(l.u64()?);
        refs.push(us(pos)?);
        p.exporta.push(Exporta { nombre, clase: r[1], padre: r[2], fuera: r[0], pos: 0, largo: us(largo)? });
    }
    debug_assert!(tope <= p.importa.len());
    // Dónde está cada exportación: detrás de la cabecera, en el orden en que se crean.
    if tres {
        for (e, pos) in p.exporta.iter_mut().zip(refs) {
            e.pos = cab.checked_add(pos).ok_or("posición imposible")?;
        }
    } else {
        let mut i = cab;
        for x in tramo(b, lotes, dep - lotes)?.as_chunks::<8>().0 {
            let (k, orden) = (le32(x, 0)? as usize, le32(x, 4)?);
            // Cada exportación aparece dos veces: al crearla y al leer sus datos.
            if orden == 1 {
                let e = p.exporta.get_mut(k).ok_or("exportación inexistente")?;
                e.pos = i;
                i = i.checked_add(e.largo).ok_or("posición imposible")?;
            }
        }
    }
    let mut suma = 0usize;
    for e in &p.exporta {
        tramo(b, e.pos, e.largo)?;
        suma = suma.saturating_add(e.largo);
    }
    let p = revisa(p, suma)?;
    let mut m = HashMap::new();
    for (e, h) in p.exporta.iter().zip(publicas).filter(|x| x.1 != 0) {
        let (mut partes, mut i) = (vec![], e.fuera);
        while i > 0 && partes.len() < 16 {
            partes.push(p.nombre_de(i));
            i = p.exporta[i as usize - 1].fuera;
        }
        partes.reverse();
        m.insert(h, Importa { nombre: e.nombre.clone(), dueno: partes.join("."), clase: p.nombre_de(e.clase).into() });
    }
    Ok((p, m))
}
fn guion(g: &Guiones, x: u64) -> Importa {
    let Some((n, mut fuera)) = g.get(&x).cloned() else { return Importa { nombre: format!("{:016x}", x & !(3 << 62)), dueno: "?".into(), clase: "?".into() } };
    let mut partes = vec![];
    while let Some((n, f)) = g.get(&fuera).filter(|_| partes.len() < 16) {
        partes.push(&**n);
        fuera = *f;
    }
    partes.reverse();
    // La tabla no dice de qué clase es cada cosa: los paquetes no tienen dueño y las funciones cuelgan de una clase.
    let clase = match partes.len() { 0 => "Package", 1 => "Class", _ => "Function" };
    Importa { nombre: n, dueno: partes.join("."), clase: clase.into() }
}
/// Paquetes que importa cada paquete, de la cabecera de un contenedor.
pub fn cabecera(b: &[u8]) -> Res<HashMap<u64, Vec<u64>>> {
    let mut l = Lector::nuevo(b, false);
    if l.u32()? != 0x496f_436e {
        return Err("cabecera de contenedor no reconocida".into());
    }
    l.u32()?;
    l.u64()?;
    let ids = (0..l.cuenta(8)?).map(|_| l.u64()).collect::<Res<Vec<_>>>()?;
    let datos = l.bloque()?;
    // Una ficha por paquete: [exportaciones, lotes] hasta la versión 1, y dos listas (cuenta, distancia).
    let mut m = HashMap::new();
    for ancho in [16, 24, 32] {
        m.clear();
        let bien = ids.iter().enumerate().all(|(k, id)| {
            let i = k * ancho + if ancho == 16 { 0 } else { ancho - 16 };
            let (Ok(n), Ok(d)) = (le32(datos, i), le32(datos, i + 4)) else { return false };
            let v = if n == 0 { Some(vec![]) } else { i.checked_add(d as usize).and_then(|i| tramo(datos, i, (n as usize).checked_mul(8)?).ok()).map(|x| x.as_chunks::<8>().0.iter().map(|x| u64::from_le_bytes(*x)).collect()) };
            v.map(|v: Vec<u64>| m.insert(*id, v)).is_some()
        });
        // Los importados son paquetes de aquí o de otro contenedor; al menos la mayoría se conoce.
        let todos: std::collections::HashSet<_> = ids.iter().collect();
        let (n, si) = m.values().flatten().fold((0, 0), |(n, s), x| (n + 1, s + todos.contains(x) as usize));
        if bien && si * 2 >= n {
            return Ok(m);
        }
    }
    Err("cabecera de contenedor no reconocida".into())
}
