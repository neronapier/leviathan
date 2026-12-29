//! Sombreadores compilados: SPIR-V, contenedores de Direct3D (DXBC y DXIL) y bibliotecas Metal.
use crate::util::*;
use crate::{Clase, Formato, Recurso};
use std::collections::BTreeMap;

pub fn formato(b: &[u8]) -> Option<Formato> {
    let c = Clase::Sombreador;
    Some(match b {
        _ if b.len() >= 20 && matches!(b[..4], [3, 2, 0x23, 7] | [7, 0x23, 2, 3]) => ("SPIR-V", c, spirv),
        _ if b.starts_with(b"DXBC") && le32(b, 20) == Ok(1) => (if trozo(b, b"DXIL").is_some() { "DXIL" } else { "DXBC" }, c, dxbc),
        _ if b.starts_with(b"MTLB") => ("Biblioteca Metal", c, metal),
        _ => return None,
    })
}

fn spirv(b: &[u8], r: &mut Recurso) -> Res<()> {
    let grande = b[0] == 7;
    let p: Vec<u32> = b.as_chunks::<4>().0.iter().map(|c| { let c = [c[0], c[1], c[2], c[3]]; if grande { u32::from_be_bytes(c) } else { u32::from_le_bytes(c) } }).collect();
    r.meta("versión", format!("{}.{}", p[1] >> 16 & 255, p[1] >> 8 & 255));
    let generador = match p[2] >> 16 { 8 => "glslang", 13 => "shaderc", 14 => "spiregg (DXC)", 7 => "SPIRV-Tools", 17 => "Tint", 28 => "naga", 6 => "LLVM/SPIR-V", 40 => "Slang", _ => "" };
    r.meta("generador", if generador.is_empty() { (p[2] >> 16).to_string() } else { generador.into() });
    let texto = |w: &[u32]| -> (String, usize) {
        let v: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
        let n = v.iter().position(|c| *c == 0).unwrap_or(v.len());
        (String::from_utf8_lossy(&v[..n]).into_owned(), n / 4 + 1)
    };
    let mut nombres: BTreeMap<u32, String> = BTreeMap::new();
    let mut deco: BTreeMap<(u32, u32), u32> = BTreeMap::new();
    let mut tipos: BTreeMap<u32, &[u32]> = BTreeMap::new();
    let mut constantes: BTreeMap<u32, u32> = BTreeMap::new();
    let (mut entradas, mut vars, mut n) = (vec![], vec![], 0usize);
    let mut i = 5;
    while i < p.len() {
        let (op, l) = (p[i] & 0xffff, (p[i] >> 16) as usize);
        let Some(o) = p.get(i + 1..i + l).filter(|_| l > 0) else {
            r.nota("instrucciones truncadas");
            break;
        };
        n += 1;
        i += l;
        match (op, o) {
            (3, [l, v, ..]) => r.meta("fuente", format!("{} {v}", ["?", "ESSL", "GLSL", "OpenCL C", "OpenCL C++", "HLSL", "C++ para OpenCL", "SYCL", "HERO C", "NZSL", "WGSL", "Slang", "Zig"].get(*l as usize).copied().unwrap_or("?"))),
            (5, [id, t @ ..]) => _ = nombres.insert(*id, texto(t).0),
            (15, [m, id, t @ ..]) => entradas.push((*m, *id, texto(t).0)),
            (16, [_, 17, x, y, z]) => r.meta("grupo local", format!("{x}x{y}x{z}")),
            (71, [id, d, v @ ..]) => _ = deco.insert((*id, *d), v.first().copied().unwrap_or(0)),
            (19..=39, [id, ..]) => _ = tipos.insert(*id, &p[i - l..i]),
            (43, [_, id, v, ..]) => _ = constantes.insert(*id, *v),
            (59, [t, id, c, ..]) => vars.push((*t, *id, *c)),
            _ => {}
        }
    }
    r.meta("instrucciones", n);
    for (m, _, t) in &entradas {
        let e = match m { 0 => "vértices", 1 => "control de teselación", 2 => "evaluación de teselación", 3 => "geometría", 4 => "fragmentos", 5 => "cómputo", 6 => "núcleo", 5364 => "tareas", 5365 => "mallas", 5313..=5318 => "trazado de rayos", _ => "otra" };
        r.meta("punto de entrada", format!("{t} ({e})"));
    }
    for (t, id, clase) in vars {
        let apuntado = tipos.get(&t).and_then(|x| x.get(3)).copied().unwrap_or(0);
        let nombre = nombres.get(&id).filter(|x| !x.is_empty()).or(nombres.get(&apuntado)).cloned().unwrap_or(format!("%{id}"));
        let tipo = tipo_spirv(apuntado, &tipos, &nombres, &constantes, 0);
        let d = |x| deco.get(&(id, x));
        match clase {
            1 | 3 => {
                if let Some(l) = d(30) {
                    r.meta(if clase == 1 { "entrada" } else { "salida" }, format!("{l}: {tipo} {nombre}"));
                }
            }
            9 => r.meta("constantes inmediatas", format!("{tipo} {nombre}")),
            _ => {
                if let Some(b) = d(33) {
                    let k = match tipos.get(&apuntado).map(|x| x[0] & 0xffff) { Some(30) if clase == 12 || deco.contains_key(&(apuntado, 3)) => "búfer de almacenamiento", Some(30) => "búfer uniforme", _ => "recurso" };
                    r.meta(k, format!("conjunto {}, enlace {b}: {tipo} {nombre}", d(34).unwrap_or(&0)));
                }
            }
        }
    }
    // El módulo se traduce en un hilo con pila propia: el analizador es recursivo.
    let copia: Vec<u8> = p.iter().flat_map(|x| x.to_le_bytes()).collect();
    let salida = std::thread::Builder::new().stack_size(64 << 20).spawn(move || protegido(|| traducir(&copia))).map_err(|e| e.to_string())?.join().unwrap_or_else(|_| Err("la traducción falló".into()));
    match salida {
        Ok(t) => {
            r.abierto("sombreador.wgsl", t.0);
            for (n, g) in t.1 {
                match g {
                    Ok(g) => r.abierto(format!("{n}.glsl"), g),
                    Err(e) => r.nota(format!("{n} no se pudo pasar a GLSL: {e}")),
                }
            }
        }
        Err(_) if tipos.values().any(|t| t[0] & 0xffff == 27) => r.nota("usa imágenes combinadas con su muestreador: se da la reflexión, sin traducir el código"),
        Err(e) => r.nota(format!("no se pudo traducir: {e}")),
    }
    Ok(())
}
fn tipo_spirv(id: u32, t: &BTreeMap<u32, &[u32]>, n: &BTreeMap<u32, String>, c: &BTreeMap<u32, u32>, prof: usize) -> String {
    let Some(x) = t.get(&id).filter(|_| prof < 16) else { return "?".into() };
    let sub = |k: usize| tipo_spirv(x.get(k).copied().unwrap_or(0), t, n, c, prof + 1);
    let a = |k: usize| x.get(k).copied().unwrap_or(0);
    match x[0] & 0xffff {
        19 => "void".into(),
        20 => "bool".into(),
        21 => format!("{}{}", if a(3) == 1 { "i" } else { "u" }, a(2)),
        22 => format!("f{}", a(2)),
        23 => format!("vec{}<{}>", a(3), sub(2)),
        24 => format!("mat{}<{}>", a(3), sub(2)),
        25 => format!("imagen{}{}", ["1D", "2D", "3D", "Cubo", "Rect", "Búfer", "Subpaso"].get(a(3) as usize).copied().unwrap_or("?"), if a(7) == 2 { " de almacenamiento" } else { "" }),
        26 => "muestreador".into(),
        27 => format!("{} con muestreador", sub(2)),
        28 => format!("{}[{}]", sub(2), c.get(&a(3)).map_or("?".into(), u32::to_string)),
        29 => format!("{}[]", sub(2)),
        30 => n.get(&id).filter(|x| !x.is_empty()).cloned().unwrap_or("estructura".into()),
        32 => format!("{}*", sub(3)),
        _ => "?".into(),
    }
}
type Glsl = Vec<(String, Result<String, String>)>;
fn traducir(b: &[u8]) -> Res<(String, Glsl)> {
    let o = naga::front::spv::Options { adjust_coordinate_space: false, ..Default::default() };
    let m = naga::front::spv::parse_u8_slice(b, &o).map_err(|e| e.to_string().lines().next().unwrap_or_default().to_string())?;
    let i = naga::valid::Validator::new(naga::valid::ValidationFlags::all(), naga::valid::Capabilities::all()).validate(&m).map_err(|e| format!("el módulo no es válido: {}", e.as_inner()))?;
    let w = naga::back::wgsl::write_string(&m, &i, naga::back::wgsl::WriterFlags::empty()).map_err(|e| e.to_string())?;
    let g = m.entry_points.iter().take(64).map(|e| {
        let mut s = String::new();
        let o = naga::back::glsl::Options { version: naga::back::glsl::Version::Desktop(450), ..Default::default() };
        let p = naga::back::glsl::PipelineOptions { shader_stage: e.stage, entry_point: e.name.clone(), multiview: None };
        // Las constantes de especialización toman su valor por defecto: GLSL no las admite sin él.
        let t = naga::back::pipeline_constants::process_overrides(&m, &i, Some((e.stage, &e.name)), &Default::default()).map_err(|e| e.to_string()).and_then(|(m, i)| {
            naga::back::glsl::Writer::new(&mut s, &m, &i, &o, &p, naga::proc::BoundsCheckPolicies::default()).and_then(|mut w| w.write()).map_err(|e| e.to_string())
        });
        (nombre_seguro(&e.name), t.map(|_| s))
    });
    let g = g.collect();
    Ok((w, g))
}

// ------------------------------------------------------------------ Direct3D

fn trozos(b: &[u8]) -> Vec<(&[u8], &[u8])> {
    let n = lu(b, 28).unwrap_or(0).min(256);
    (0..n).filter_map(|k| { let i = lu(b, 32 + k * 4).ok()?; Some((tramo(b, i, 4).ok()?, tramo(b, i.checked_add(8)?, lu(b, i + 4).ok()?).ok()?)) }).collect()
}
fn trozo<'a>(b: &'a [u8], t: &[u8]) -> Option<&'a [u8]> {
    trozos(b).into_iter().find(|x| x.0 == t).map(|x| x.1)
}
const ETAPAS: [&str; 16] = ["píxeles", "vértices", "geometría", "hull", "domain", "cómputo", "biblioteca", "generación de rayos", "intersección", "any hit", "closest hit", "miss", "callable", "mallas", "amplificación", "nodo"];

fn dxbc(b: &[u8], r: &mut Recurso) -> Res<()> {
    let v = trozos(b);
    if v.len() < lu(b, 28)? {
        r.nota("contenedor truncado: faltan partes");
    }
    r.meta("partes", v.iter().map(|x| cadena(x.0)).collect::<Vec<_>>().join(" "));
    r.meta("huella", tramo(b, 4, 16)?.iter().map(|x| format!("{x:02x}")).collect::<String>());
    for (t, d) in v {
        let e = match t {
            b"SHDR" | b"SHEX" | b"DXIL" => version(t, d, r),
            b"RDEF" => rdef(d, r),
            b"ISGN" | b"OSGN" | b"PCSG" | b"OSG5" | b"ISG1" | b"OSG1" | b"PSG1" => firma(t, d, r),
            b"PSV0" => psv(d, r),
            b"STAT" if d.len() < 400 => le32(d, 0).map(|n| r.meta("instrucciones", n)),
            b"ILDN" => le16(d, 2).and_then(|n| tramo(d, 4, n as usize)).map(|n| r.meta("nombre de depuración", cadena(n))),
            b"Aon9" => {
                r.meta("incluye", "versión para nivel 9");
                Ok(())
            }
            _ => Ok(()),
        };
        if let Err(e) = e {
            r.nota(format!("parte {}: {e}", cadena(t)));
        }
    }
    Ok(())
}
fn version(t: &[u8], d: &[u8], r: &mut Recurso) -> Res<()> {
    let x = le32(d, 0)?;
    r.meta("etapa", ETAPAS.get((x >> 16) as usize).copied().unwrap_or("desconocida"));
    r.meta("modelo", format!("{}.{}", x >> 4 & 15, x & 15));
    if t == b"DXIL" {
        r.meta("versión de DXIL", format!("{}.{}", le32(d, 12)? >> 8, le32(d, 12)? & 255));
        let ini = 8usize.checked_add(lu(d, 16)?).ok_or("cabecera dañada")?;
        let bc = tramo(d, ini, lu(d, 20)?)?;
        r.abierto("programa.bc", bc);
        r.nota("el programa es código de bits de LLVM 3.7: se extrae, sin decompilar");
    } else {
        r.nota("el código de bytes de Direct3D no se decompila");
    }
    Ok(())
}
fn firma(t: &[u8], d: &[u8], r: &mut Recurso) -> Res<()> {
    let nombre = match t[0] { b'I' => "entrada", b'O' => "salida", _ => "constante de parche" };
    // El tamaño de cada elemento depende de la variante.
    let (paso, antes) = match t { b"ISG1" | b"OSG1" | b"PSG1" => (32, 4), b"OSG5" => (28, 4), _ => (24, 0) };
    for k in 0..lu(d, 0)?.min(256) {
        let e = tramo(d, 8 + k * paso + antes, 24.min(paso - antes))?;
        let n = cadena(d.get(lu(e, 0)?..).unwrap_or_default());
        let tipo = ["?", "uint", "int", "float"].get(lu(e, 12)?).copied().unwrap_or("?");
        let m = u8e(e, 20)?;
        let m: String = "xyzw".chars().enumerate().filter(|c| m >> c.0 & 1 == 1).map(|c| c.1).collect();
        let reg = le32(e, 16)?;
        r.meta(nombre, format!("{n}{} {tipo} {}.{m}", le32(e, 4)?, if reg == u32::MAX { "especial".into() } else { format!("r{reg}") }));
    }
    Ok(())
}
fn rdef(d: &[u8], r: &mut Recurso) -> Res<()> {
    let txt = |i: usize| -> Res<String> { Ok(cadena(d.get(lu(d, i)?..).ok_or("texto fuera de rango")?)) };
    let (ncb, pcb, nb, pb) = (lu(d, 0)?, lu(d, 4)?, lu(d, 8)?, lu(d, 12)?);
    r.meta("compilador", txt(24)?);
    // Desde el modelo 5, la cabecera dice cuánto ocupa cada registro.
    let (tcb, tb, tv) = if tramo(d, 28, 4).is_ok_and(|m| m == b"RD11" || m == b"\x13\x13D%") { (lu(d, 36)?, lu(d, 40)?, lu(d, 44)?) } else { (24, 32, 24) };
    if tcb < 24 || tb < 32 || tv < 24 {
        return Err("tamaños imposibles".into());
    }
    for k in 0..nb.min(1024) {
        let i = pb.saturating_add(k * tb);
        let clase = ["cbuffer", "tbuffer", "textura", "muestreador", "UAV", "estructurado", "UAV estructurado", "ByteAddress", "UAV ByteAddress", "UAV append", "UAV consume", "UAV con contador"].get(lu(d, i + 4)?).copied().unwrap_or("?");
        let reg = match lu(d, i + 4)? { 0 => 'b', 3 => 's', 4 | 6 | 8..=11 => 'u', _ => 't' };
        let esp = if tb >= 40 && le32(d, i + 32)? > 0 { format!(", space{}", le32(d, i + 32)?) } else { String::new() };
        r.meta("recurso", format!("{} : {clase} {reg}{}{esp}", txt(i)?, le32(d, i + 20)?));
    }
    for k in 0..ncb.min(256) {
        let i = pcb.saturating_add(k * tcb);
        let mut s = format!("{} ({} bytes)", txt(i)?, le32(d, i + 12)?);
        for v in 0..lu(d, i + 4)?.min(4096) {
            let q = lu(d, i + 8)?.saturating_add(v * tv);
            let t = lu(d, q + 16)?;
            let (c, b, f, n, e) = (le16(d, t)?, le16(d, t + 2)?, le16(d, t + 4)?, le16(d, t + 6)?, le16(d, t + 8)?);
            let base = match b { 1 => "bool", 2 => "int", 3 => "float", 19 => "uint", 39 => "double", _ => "?" };
            let forma = match c { 0 => base.into(), 1 => format!("{base}{n}"), 2 | 3 => format!("{base}{f}x{n}"), 5 => "struct".into(), _ => "?".into() };
            s += &format!("\n  +{} {forma} {}{}", le32(d, q + 4)?, txt(q)?, if e > 0 { format!("[{e}]") } else { String::new() });
        }
        r.meta("constantes", s);
    }
    Ok(())
}
fn psv(d: &[u8], r: &mut Recurso) -> Res<()> {
    let i = 4usize.saturating_add(lu(d, 0)?);
    let n = lu(d, i)?;
    if n == 0 {
        return Ok(());
    }
    let paso = lu(d, i + 4)?;
    if paso < 16 {
        return Err("tamaños imposibles".into());
    }
    for k in 0..n.min(1024) {
        let e = tramo(d, i + 8 + k * paso, 16)?;
        let (t, reg) = match le32(e, 0)? { 1 => ("muestreador", 's'), 2 => ("cbuffer", 'b'), 3 => ("textura o búfer", 't'), 4 => ("ByteAddress", 't'), 5 => ("estructurado", 't'), 6 => ("UAV", 'u'), 7 => ("UAV ByteAddress", 'u'), 8 => ("UAV estructurado", 'u'), 9 => ("UAV con contador", 'u'), _ => ("?", '?') };
        r.meta("recurso", format!("{t} {reg}{}, space{}", le32(e, 8)?, le32(e, 4)?));
    }
    Ok(())
}

fn metal(b: &[u8], r: &mut Recurso) -> Res<()> {
    let mut i = us(le64(b, 24)?)?;
    let n = lu(b, i)?;
    r.meta("funciones", n);
    i += 4;
    for _ in 0..n.min(10_000) {
        let fin = i.saturating_add(lu(b, i)?);
        let mut p = i + 4;
        while p + 6 <= fin {
            let (t, l) = (tramo(b, p, 4)?, le16(b, p + 4)? as usize);
            if t == b"ENDT" {
                break;
            }
            if t == b"NAME" {
                r.meta("función", cadena(tramo(b, p + 6, l)?));
            }
            p += 6 + l;
        }
        if fin <= i {
            return Err("lista de funciones dañada".into());
        }
        i = fin;
    }
    r.nota("el programa es código de bits de LLVM: no se decompila");
    Ok(())
}
