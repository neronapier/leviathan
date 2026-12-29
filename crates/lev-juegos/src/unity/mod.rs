//! Juegos hechos con Unity.
pub mod arbol;
pub mod binario;
pub mod clases;
pub mod il2cpp;
pub mod paquete;
pub mod serie;

use crate::util::*;
use crate::{Arbol, Extraido, Informe};
use clases::{Campos, Datos, Version};
use rayon::prelude::*;
use serie::{Objeto, Ref, Serie};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

/// Archivos que se citan entre sí: los de la carpeta de datos o los de un paquete.
pub struct Grupo<'a> {
    pub series: Vec<String>,
    pub leer: &'a (dyn Fn(&str) -> Option<Arc<Vec<u8>>> + Sync),
    /// Parte de un archivo de datos (.resS, .resource), por su nombre sin carpeta.
    pub trozo: &'a (dyn Fn(&str, u64, u64) -> Option<Vec<u8>> + Sync),
    /// Carpeta de salida.
    pub base: String,
}
const SIN_CAMPOS: &str = "sin descripción de campos: solo en el catálogo";
fn hoja(r: &str) -> &str {
    r.rsplit(['/', '\\']).next().unwrap_or(r)
}
type Clave = (String, i64);
/// A qué objeto apunta una referencia hecha desde el archivo `de`.
fn destino(s: &Serie, de: &str, r: Ref) -> Option<Clave> {
    let a = match r.archivo {
        0 => hoja(de),
        n => hoja(s.externos.get(usize::try_from(n).ok()? - 1)?),
    };
    Some((a.to_lowercase(), r.id))
}
#[derive(Default)]
struct Nombres {
    rutas: HashMap<Clave, String>,
    guiones: HashMap<Clave, String>,
}

struct Lista<'a, 'b> {
    s: &'b Serie,
    b: &'a [u8],
    v: Version,
}
/// Lo leído con la descripción de campos: el valor y los bloques de bytes que cita.
type Leido<'a> = (serde_json::Value, Vec<&'a [u8]>);
impl<'a> Lista<'a, '_> {
    fn lector(&self, o: &Objeto) -> Lector<'a> {
        Lector::nuevo(&self.b[o.datos.clone()], self.s.grande)
    }
    fn con_arbol(&self, o: &Objeto) -> Option<Res<Leido<'a>>> {
        let t = self.s.tipos.get(o.tipo).filter(|t| !t.arbol.is_empty())?;
        let mut x = arbol::Lectura::nueva(&t.arbol, o.datos.len());
        Some(x.objeto(&mut self.lector(o)).map(|v| (v, x.crudos)))
    }
    fn guion(&self, o: &Objeto) -> Option<String> {
        let g = match self.con_arbol(o) {
            Some(x) => { let (v, crudos) = x.ok()?; Campos { v: &v, crudos: &crudos }.guion() }
            None => clases::guion(self.lector(o)).ok()?,
        };
        Some(if g.espacio.is_empty() { g.clase } else { format!("{}.{}", g.espacio, g.clase) })
    }
    fn indice(&self, o: &Objeto) -> Vec<(String, Ref)> {
        match self.con_arbol(o) {
            Some(x) => x.map(|(v, crudos)| Campos { v: &v, crudos: &crudos }.indice()).unwrap_or_default(),
            None if o.clase == 147 => clases::gestor_inicio(self.lector(o)),
            None => clases::indice(self.lector(o)).unwrap_or_default(),
        }
    }
}

/// Extrae todos los objetos de un grupo.
pub fn grupo(g: &Grupo, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let mut n = Nombres::default();
    for a in &g.series {
        let Some(b) = (g.leer)(a) else { continue };
        let Ok(s) = serie::abrir(&b) else { continue };
        let l = Lista { s: &s, b: &b, v: clases::version(&s.version) };
        for o in &s.objetos {
            match o.clase {
                115 => _ = l.guion(o).map(|t| n.guiones.insert((hoja(a).to_lowercase(), o.id), t)),
                142 | 147 => l.indice(o).into_iter().for_each(|(t, r)| if let Some(c) = destino(&s, a, r) { n.rutas.entry(c).or_insert(t); }),
                _ => {}
            }
        }
    }
    for a in &g.series {
        let Some(b) = (g.leer)(a) else {
            inf.nota(format!("{}{a}: no se pudo leer", g.base));
            continue;
        };
        if let Err(e) = una(g, a, &b, &n, inf, salida) {
            inf.nota(format!("{}{a}: {e}", g.base));
        }
    }
}
struct Hecho {
    linea: String,
    /// Extensión y datos.
    archivos: Vec<(String, Vec<u8>)>,
    nombre: String,
    carpeta: String,
    nota: Option<(String, String)>,
}
fn una(g: &Grupo, a: &str, b: &[u8], n: &Nombres, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) -> Res<()> {
    let s = serie::abrir(b)?;
    let base = format!("{}{}/", g.base, ruta_segura(a));
    let l = Lista { s: &s, b, v: clases::version(&s.version) };
    let mut catalogo = String::from("id,clase,guion,nombre,ruta,bytes,archivo\n");
    let mut usados = HashSet::new();
    let mut fallos: BTreeMap<(String, String), usize> = BTreeMap::new();
    for tanda in s.objetos.chunks(256) {
        let v: Vec<Hecho> = tanda.par_iter().map(|o| objeto(g, a, &l, o, n)).collect();
        for (o, h) in tanda.iter().zip(v) {
            let mut destino = String::new();
            for (ext, datos) in h.archivos {
                let mut r = format!("{base}{}/{}{ext}", h.carpeta, h.nombre);
                if !usados.insert(r.to_lowercase()) {
                    r = format!("{base}{}/{}_{}{ext}", h.carpeta, h.nombre, o.id);
                    usados.insert(r.to_lowercase());
                }
                if destino.is_empty() {
                    destino.clone_from(&r);
                }
                salida(Extraido { ruta: r, datos });
            }
            catalogo += &format!("{},{}{},{}\n", o.id, h.linea, o.datos.len(), csv(destino.strip_prefix(&base).unwrap_or_default()));
            if let Some(f) = h.nota {
                *fallos.entry(f).or_default() += 1;
            }
        }
    }
    let (sin, resto): (Vec<_>, Vec<_>) = fallos.into_iter().partition(|f| f.0.1 == SIN_CAMPOS);
    if !sin.is_empty() {
        inf.nota(format!("{base}: {} objetos de {} clases sin descripción de campos: solo en el catálogo", sin.iter().map(|x| x.1).sum::<usize>(), sin.len()));
    }
    for ((c, e), k) in resto {
        inf.nota(format!("{base}: {k} × {c}: {e}"));
    }
    salida(Extraido { ruta: format!("{base}objetos.csv"), datos: catalogo.into_bytes() });
    Ok(())
}
fn objeto(g: &Grupo, a: &str, l: &Lista, o: &Objeto, n: &Nombres) -> Hecho {
    let clase = clases::nombre_clase(o.clase);
    let ruta = n.rutas.get(&(hoja(a).to_lowercase(), o.id)).cloned().unwrap_or_default();
    let mut h = Hecho { linea: String::new(), archivos: vec![], nombre: String::new(), carpeta: nombre_seguro(&clase), nota: None };
    let leido = l.con_arbol(o);
    let mut nombre = String::new();
    let r = protegido(|| contenido(g, l, o, &leido, &ruta, &mut nombre, &mut h.archivos));
    if let Err(e) = r {
        h.nota = Some((clase.clone(), e));
    }
    if nombre.is_empty() && let Some(Ok((v, _))) = &leido {
        nombre = v["m_Name"].as_str().unwrap_or_default().into();
    }
    match leido {
        Some(Ok((v, crudos))) => volcar(v, &crudos, &mut h.archivos),
        Some(Err(e)) => h.nota = Some((clase.clone(), e)),
        None => {}
    }
    // Un MonoBehaviour se conoce por su guion.
    let mut guion = String::new();
    if o.clase == 114 {
        let k = l.s.tipos.get(o.tipo).map_or(-1, |t| t.guion);
        let r = usize::try_from(k).ok().and_then(|k| l.s.guiones.get(k)).copied();
        guion = r.and_then(|r| destino(l.s, a, r)).and_then(|c| n.guiones.get(&c)).cloned().unwrap_or_default();
        if !guion.is_empty() {
            h.carpeta = format!("MonoBehaviour/{}", nombre_seguro(&guion));
        }
    }
    if o.clase == 115 {
        guion = n.guiones.get(&(hoja(a).to_lowercase(), o.id)).cloned().unwrap_or_default();
    }
    h.nombre = if nombre.is_empty() { o.id.to_string() } else { nombre_seguro(&nombre) };
    h.linea = format!("{},{},{},{},", csv(&clase), csv(&guion), csv(&nombre), csv(&ruta));
    h
}
/// Los bloques de bytes largos van aparte; los cortos, en hexadecimal dentro del JSON.
fn volcar(mut v: serde_json::Value, crudos: &[&[u8]], archivos: &mut Vec<(String, Vec<u8>)>) {
    fn cambiar(v: &mut serde_json::Value, crudos: &[&[u8]], sueltos: &mut Vec<(String, Vec<u8>)>) {
        match v {
            serde_json::Value::Object(m) => {
                if let Some(k) = m.get(arbol::CRUDO).and_then(|x| x.as_u64()) {
                    let b = crudos.get(k as usize).copied().unwrap_or_default();
                    if b.len() <= 256 {
                        *v = serde_json::json!({ "hex": hex(b) });
                    } else {
                        let ext = format!(".{}.bin", sueltos.len());
                        *v = serde_json::json!({ "archivo": ext, "bytes": b.len() });
                        sueltos.push((ext, b.to_vec()));
                    }
                } else {
                    m.values_mut().for_each(|x| cambiar(x, crudos, sueltos));
                }
            }
            serde_json::Value::Array(a) => a.iter_mut().for_each(|x| cambiar(x, crudos, sueltos)),
            _ => {}
        }
    }
    let mut sueltos = vec![];
    cambiar(&mut v, crudos, &mut sueltos);
    if !archivos.is_empty() {
        // Su contenido ya salió en formato propio.
        sueltos.clear();
    }
    archivos.push((".json".into(), serde_json::to_vec_pretty(&v).unwrap_or_default()));
    archivos.extend(sueltos);
}
fn contenido(g: &Grupo, l: &Lista, o: &Objeto, leido: &Option<Res<Leido>>, ruta: &str, nombre: &mut String, archivos: &mut Vec<(String, Vec<u8>)>) -> Res<()> {
    let campos = match leido {
        Some(Ok((v, crudos))) => Some(Campos { v, crudos }),
        Some(Err(_)) => return Ok(()),
        None => None,
    };
    let traer = |d: &Datos| -> Res<Vec<u8>> {
        match d {
            Datos::Aqui(b) => Ok(b.to_vec()),
            Datos::Fuera { ruta, pos, largo } => (g.trozo)(hoja(ruta), *pos, *largo).ok_or_else(|| format!("no está {} o le faltan datos", hoja(ruta))),
        }
    };
    let ext_original = hoja(ruta).rsplit_once('.').map(|x| format!(".{}", x.1)).filter(|e| e.len() <= 12);
    let lector = l.lector(o);
    match o.clase {
        49 => {
            let (n, d) = match &campos {
                Some(c) => (c.txt("m_Name"), match c.v["m_Script"].as_str() { Some(_) => crudo_de_texto(lector)?, None => return Err("texto sin contenido".into()) }),
                None => clases::texto(lector)?,
            };
            *nombre = n;
            // Un nombre que ya trae su extensión la conserva.
            let ext = if nombre.contains('.') { String::new() } else { ext_original.unwrap_or_else(|| if std::str::from_utf8(d).is_ok() { ".txt" } else { ".bytes" }.into()) };
            archivos.push((ext, d.to_vec()));
        }
        28 => {
            let t = match &campos { Some(c) => c.textura()?, None => clases::textura(lector, l.v, l.s.version.contains('c'))? };
            nombre.clone_from(&t.nombre);
            if t.ancho == 0 || t.alto == 0 {
                return Ok(());
            }
            let d = traer(&t.datos)?;
            if l.s.plataforma == 11 {
                return Err("textura de Xbox 360: orden de bytes propio, sin conversión".into());
            }
            archivos.push((".png".into(), png(t.ancho, t.alto, &clases::decodificar(&t, &d)?)?));
        }
        83 => {
            let s = match &campos { Some(c) => c.sonido()?, None => clases::sonido(lector, l.v)? };
            nombre.clone_from(&s.nombre);
            let d = traer(&s.datos)?;
            match clases::fsb(&d) {
                Ok((e, d)) => archivos.push((format!(".{e}"), d)),
                Err(e) => {
                    archivos.push((if d.starts_with(b"FSB5") { ".fsb" } else { ".bin" }.into(), d));
                    return Err(e);
                }
            }
        }
        128 => {
            let c = campos.as_ref().ok_or(SIN_CAMPOS)?;
            *nombre = c.txt("m_Name");
            if let Some(d) = c.fuente().filter(|d| !d.is_empty()) {
                archivos.push((if d.starts_with(b"OTTO") { ".otf" } else { ".ttf" }.into(), d));
            }
        }
        329 => {
            let s = campos.as_ref().ok_or(SIN_CAMPOS)?.video()?;
            nombre.clone_from(&s.nombre);
            archivos.push((ext_original.unwrap_or(".mp4".into()), traer(&s.datos)?));
        }
        115 | 142 | 147 => {}
        // Con el nombre basta para el catálogo.
        1 => *nombre = if campos.is_none() { clases::nombre_objeto(lector).unwrap_or_default() } else { String::new() },
        _ if campos.is_none() => {
            if clases::empieza_por_nombre(o.clase) {
                *nombre = clases::primer_nombre(lector).unwrap_or_default();
            }
            return Err(SIN_CAMPOS.into());
        }
        _ => {}
    }
    Ok(())
}
/// El contenido de un TextAsset puede no ser UTF-8: se toma en bruto.
fn crudo_de_texto<'a>(l: Lector<'a>) -> Res<&'a [u8]> {
    clases::texto(l).map(|x| x.1)
}

/// Extrae un AssetBundle.
pub fn paquete(ruta: &str, b: &[u8], inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) -> Res<()> {
    let p = paquete::abrir(b)?;
    let dato = |n: &str| p.nodos.iter().find(|x| x.0 == n || hoja(&x.0) == n).map(|x| &p.datos[x.1.clone()]);
    let mut series = vec![];
    let base = format!("{}/", ruta_segura(ruta));
    for (n, r) in &p.nodos {
        let d = &p.datos[r.clone()];
        if serie::es(d) {
            series.push(n.clone());
        } else if !n.ends_with(".resS") && !n.ends_with(".resource") {
            salida(Extraido { ruta: format!("{base}{}", ruta_segura(n)), datos: d.to_vec() });
        }
    }
    let g = Grupo {
        series,
        leer: &|n| dato(n).map(|d| Arc::new(d.to_vec())),
        trozo: &|n, i, k| tramo(dato(n)?, usize::try_from(i).ok()?, usize::try_from(k).ok()?).ok().map(<[u8]>::to_vec),
        base,
    };
    grupo(&g, inf, salida);
    Ok(())
}

/// Todos los contenedores de Unity de la carpeta.
pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    codigo(a, inf, salida);
    // Cada carpeta de datos es un grupo.
    let mut carpetas: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut paquetes = vec![];
    for r in a.rutas() {
        let c = a.trozo(r, 0, 64);
        if paquete::es(&c) {
            paquetes.push(r.clone());
        } else if parece_serie(&c, a.largo(r)) {
            let d = r.rsplit_once('/').map_or("", |x| x.0);
            let d = d.strip_suffix("/Resources").or(d.strip_suffix("Resources")).unwrap_or(d);
            carpetas.entry(d.into()).or_default().push(r.clone());
        }
    }
    for (d, series) in carpetas {
        let p = if d.is_empty() { String::new() } else { d + "/" };
        let trozo = |n: &str, i: u64, k: u64| -> Option<Vec<u8>> {
            let r = format!("{p}{n}");
            if i.checked_add(k)? > a.largo(&r) || k > TOPE as u64 {
                return None;
            }
            Some(a.trozo(&r, i, k as usize)).filter(|v| v.len() as u64 == k)
        };
        grupo(&Grupo { series, leer: &|n| a.leer(n), trozo: &trozo, base: String::new() }, inf, salida);
    }
    for r in paquetes {
        let e = a.leer(&r).ok_or("no se pudo leer".to_string()).and_then(|b| paquete(&r, &b, inf, salida));
        if let Err(e) = e {
            inf.nota(format!("{r}: {e}"));
        }
    }
}
/// Código del juego: con IL2CPP, sus declaraciones y direcciones; con Mono, dónde están los ensamblados.
fn codigo(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let mut metadatos = vec![];
    let mut binarios = vec![];
    let mut ensamblados = 0;
    for r in a.rutas() {
        match hoja(r).to_lowercase().as_str() {
            "global-metadata.dat" => metadatos.push(r),
            "gameassembly.dll" | "gameassembly.so" | "gameassembly.dylib" | "libil2cpp.so" => binarios.push(r),
            n if n.ends_with(".dll") && r.contains("Managed/") => ensamblados += 1,
            _ => {}
        }
    }
    if ensamblados > 0 && metadatos.is_empty() {
        inf.nota(format!("Unity con Mono: {ensamblados} ensamblados de .NET en Managed, que decompila lev-dotnet"));
    }
    for m in &metadatos {
        if binarios.is_empty() {
            inf.nota(format!("{m}: no está el ejecutable de IL2CPP que le corresponde"));
        }
        // Un juego puede traer el mismo código para varios procesadores.
        for b in &binarios {
            let r = protegido(|| {
                let (dm, db) = (a.leer(m).ok_or("no se pudo leer")?, a.leer(b).ok_or("no se pudo leer")?);
                let md = il2cpp::Metadatos::abrir(dm.to_vec())?;
                il2cpp::Programa::nuevo(md, binario::Binario::abrir(&db)?)
            });
            let p = match r {
                Ok(p) => p,
                Err(e) => {
                    inf.nota(format!("{b} con {m}: {e}"));
                    continue;
                }
            };
            let base = format!("{}/il2cpp/", ruta_segura(b));
            for (k, i) in p.imagenes.iter().enumerate() {
                salida(Extraido { ruta: format!("{base}{}.cs", nombre_seguro(&i.nombre)), datos: p.declaraciones(k).into_bytes() });
            }
            let mut t = String::from("direccion,imagen,tipo,firma\n");
            for x in p.metodos() {
                t += &format!("{:#x},{},{},{}\n", x.direccion, csv(&x.imagen), csv(&x.tipo), csv(&x.firma));
            }
            salida(Extraido { ruta: format!("{base}metodos.csv"), datos: t.into_bytes() });
            let mut t = String::from("indice,texto\n");
            for (k, x) in p.md.literales().iter().enumerate() {
                t += &format!("{k},{}\n", csv(x));
            }
            salida(Extraido { ruta: format!("{base}literales.csv"), datos: t.into_bytes() });
        }
    }
}
/// Solo con el principio del archivo y su tamaño.
pub fn parece_serie(c: &[u8], largo: u64) -> bool {
    let be = |i: usize| c.get(i..i + 4).map_or(0, |x| u32::from_be_bytes([x[0], x[1], x[2], x[3]])) as u64;
    match be(8) {
        9..=21 => be(4) == largo && c.get(16).is_some_and(|x| *x < 2) && c.get(20).is_some_and(u8::is_ascii_digit),
        22..=30 => be(24) << 32 | be(28) == largo && c.get(48).is_some_and(u8::is_ascii_digit),
        _ => false,
    }
}
