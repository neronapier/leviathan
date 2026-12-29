//! Analizador semántico y reconstructor de proyectos de Leviathan: ordena, relaciona e interpreta
//! lo que entregan los motores y lo escribe como un proyecto. Véase `../PROYECTO.md`.
//!
//! ```
//! use lev_proyecto::{material::*, reconstruir, Material, Opciones};
//! let f = Funcion { dir: 0x1000, nombre: "fun_1000".into(), texto: "int fun_1000(void)\n{\n    return 7;\n}\n".into(), ..Default::default() };
//! let u = Unidad { nombre: "demo".into(), lenguaje: "c".into(), principal: Some(0x1000), funciones: vec![f], ..Default::default() };
//! let p = reconstruir(&Material { nombre: "demo".into(), unidades: vec![u] }, &Opciones::default());
//! assert!(p.texto("src/principal.c").unwrap().contains("int principal(void)"));
//! ```
#![forbid(unsafe_code)]
pub mod constantes;
pub mod ancla;
mod comprobar;
mod emitir;
mod gestionado;
#[doc(hidden)]
pub mod grafo;
mod informe;
pub mod material;
#[doc(hidden)]
pub mod modulos;
#[doc(hidden)]
pub mod origen;
#[doc(hidden)]
pub mod proposito;
pub mod proyecto;
mod relaciones;
mod rutas;
#[doc(hidden)]
pub mod texto;
#[doc(hidden)]
pub mod tipos;

pub use ancla::{Ancla, CampoPropio, CorreccionTipos, Propia, QueHay};
pub use comprobar::comprobar;
pub use material::Material;
pub use proyecto::*;

use grafo::Indice;
use rayon::prelude::*;
use rutas::Unicos;
use rustc_hash::{FxHashMap, FxHashSet};
use texto::{a_nombre, de_cabecera, es_nombre, piezas, Pieza};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Opciones {
    /// Los nombres propuestos con esta certeza o mejor se aplican al código; `None` solo los anota.
    pub renombrar: Option<Certeza>,
    /// Sin archivos solo se obtienen las conclusiones.
    pub archivos: bool,
}
impl Default for Opciones {
    fn default() -> Self {
        Opciones { renombrar: Some(Certeza::Deducido), archivos: true }
    }
}

struct Analisis {
    grupos: Vec<modulos::Grupo>,
    origenes: origen::Origenes,
    tipos: Vec<Tipo>,
    campos: Vec<tipos::UsoCampo>,
    conc_tipos: Vec<Conclusion>,
    sentidos: Vec<proposito::Sentido>,
}

/// Tipos de una unidad, los mismos que usa `reconstruir`: no dependen de los textos. La posición de cada
/// uno es la que citan sus campos.
pub fn tipos_de(u: &material::Unidad) -> Vec<Tipo> {
    let i = Indice::nuevo(u, 0);
    tipos::tipos(&i, &propias(&origen::separar(&i)), &mut vec![])
}
/// Declaraciones de C de los tipos; `usados` si el código se apoya en ellas.
pub fn declarar_tipos(t: &[Tipo], usados: bool) -> String {
    emitir::cabecera_tipos(t, usados)
}
fn propias(o: &origen::Origenes) -> Vec<bool> {
    o.de.iter().map(|o| matches!(o, Origen::Propio | Origen::Compilador)).collect()
}

pub fn reconstruir(m: &Material, op: &Opciones) -> Proyecto {
    let mut p = Proyecto { nombre: m.nombre.clone(), ..Default::default() };
    let ix: Vec<Indice> = m.unidades.par_iter().enumerate().map(|(n, u)| Indice::nuevo(u, n as u32)).collect();
    grafo::relacionar(&ix, &mut p.relaciones);
    let juntas: FxHashSet<String> = emitir::hermanas(m).iter().map(|x| emitir::archivo(&m.unidades[x.1].nombre)).collect();
    for (n, u) in m.unidades.iter().enumerate() {
        p.relaciones.archivos.extend(gestionado::relacionar(u, n as u32));
    }
    let an: Vec<Analisis> = ix.par_iter().map(|i| {
        let origenes = origen::separar(i);
        let grupos = modulos::agrupar(i, &origenes, &modulos::PESOS);
        let propias = propias(&origenes);
        let mut conc_tipos = vec![];
        let (tipos, campos) = tipos::con_usos(i, &propias, &mut conc_tipos);
        let sentidos = proposito::interpretar(i, &origenes, &tipos);
        Analisis { grupos, origenes, tipos, campos, conc_tipos, sentidos }
    }).collect();

    let mut rutas = rutas::Rutas::default();
    let informe = rutas.unica("INFORME.md");
    let tabla = rutas.unica("nombres.tsv");
    let varias = m.unidades.len() > 1;
    let mut raices: Vec<String> = vec![];
    let mut nombres_mod = Unicos::con(&["comun", "tipos", "datos"]);
    let mut carpetas = Unicos::default();
    let mut cmakes = vec![];
    for (i, a) in ix.iter().zip(an) {
        let Analisis { grupos, origenes, tipos, campos, conc_tipos, sentidos } = a;
        for r in &i.repetidas {
            let f = &i.u.funciones[*r as usize];
            p.notas.push(format!("La función {:#x} de {} llegó repetida: se conserva la primera{}.", f.dir, i.u.nombre, if i.f[i.pos[&f.dir] as usize].texto == f.texto { "" } else { " y se descarta otra con texto distinto" }));
        }
        let raiz = if varias {
            carpetas.toma(&emitir::nombre_proyecto(&i.u.nombre), |_| true) + "/"
        } else { String::new() };
        raices.push(raiz.clone());

        // Tipos: se numeran a continuación de los de otras unidades.
        let salto = p.tipos.len() as u32;
        for mut c in conc_tipos {
            if let Sujeto::Tipo(k) = &mut c.sujeto { *k += salto }
            p.conclusiones.push(c);
        }

        // Módulos.
        let primero = p.modulos.len() as u32;
        let metodo: FxHashMap<u64, usize> = tipos.iter().enumerate().filter(|t| t.1.certeza == Certeza::Hecho).flat_map(|(k, t)| t.metodos.iter().map(move |m| (*m, k))).collect();
        for g in &grupos {
            let (nombre, porque) = nombrar(i, g, &sentidos, &tipos, &metodo, &mut nombres_mod);
            let mut evidencia = g.evidencia.clone();
            evidencia.extend(porque);
            p.conclusiones.push(Conclusion { sujeto: Sujeto::Modulo(p.modulos.len() as u32), tema: Tema::Modulo, texto: format!("{nombre}: {} funciones", g.funciones.len()), certeza: g.certeza, evidencia });
            p.modulos.push(Modulo { unidad: i.n, nombre, origen: g.origen, funciones: g.funciones.iter().map(|k| i.f[*k as usize].dir).collect(), usa: vec![], certeza: g.certeza, archivos: vec![] });
        }
        emitir::dependencias(i, &mut p.modulos[primero as usize..], primero);
        p.grafos.push(relaciones::obra(i, &tipos, &campos, &p.modulos[primero as usize..]));

        for (k, f) in i.f.iter().enumerate() {
            let su = Sujeto::Funcion(Ref { unidad: i.n, dir: f.dir });
            if let Some((c, e)) = &origenes.porque[k] {
                p.conclusiones.push(Conclusion { sujeto: su.clone(), tema: Tema::Origen, texto: match origenes.de[k] { Origen::Arranque => "código de arranque", Origen::Compilador => "lo añade el compilador", _ => "función de biblioteca" }.into(), certeza: *c, evidencia: vec![e.clone()] });
            }
            for (t, c, e) in &sentidos[k].propositos { p.conclusiones.push(Conclusion { sujeto: su.clone(), tema: Tema::Proposito, texto: t.clone(), certeza: *c, evidencia: e.clone() }) }
        }
        for r in &i.u.archivos.is_empty().then_some(()).into_iter().flat_map(|_| p.relaciones.sin_uso_conocido.iter().filter(|r| r.unidad == i.n)).copied().collect::<Vec<_>>() {
            p.conclusiones.push(Conclusion { sujeto: Sujeto::Funcion(*r), tema: Tema::Inalcanzable, texto: "sin uso conocido".into(), certeza: Certeza::Propuesto, evidencia: vec![Evidencia::en(r.dir, "ninguna función alcanzable la llama ni la cita, y ningún dato guarda su dirección")] });
        }

        let (finales, tr) = renombres(i, &sentidos, op, &mut p);
        if op.archivos {
            if !i.f.is_empty() {
                let notas_f: Vec<String> = sentidos.iter().map(|s| s.propositos.iter().take(2).map(|x| format!("{} ({})", x.0, x.1.texto())).collect::<Vec<_>>().join("; ")).collect();
                let v = emitir::unidad(i, &mut p.modulos[primero as usize..], &finales, &tr, &notas_f, &tipos, &raiz, &juntas, &mut rutas, &mut p.notas);
                for x in v {
                    let a = p.archivos.len() as u32;
                    p.sitios.extend(x.sitios.into_iter().map(|(d, ini, fin, comentada)| Sitio { de: Ref { unidad: i.n, dir: d }, archivo: a, ini, fin, comentada }));
                    p.archivos.push(ArchivoSalida { ruta: x.ruta, contenido: Contenido::Texto(x.texto) });
                }
                cmakes.push(raiz.trim_end_matches('/').to_string());
            }
            if !i.u.archivos.is_empty() {
                let v = gestionado::emitir(i.u, i.n, &raiz, &mut rutas, &mut p.conclusiones, &mut p.notas);
                p.archivos.extend(v.into_iter().map(|(ruta, t)| ArchivoSalida { ruta, contenido: Contenido::Texto(t) }));
            }
            for (k, r) in i.u.recursos.iter().enumerate() {
                p.archivos.push(ArchivoSalida { ruta: rutas.unica(&format!("{raiz}recursos/{}", r.ruta)), contenido: Contenido::Recurso { unidad: i.n, recurso: k as u32 } });
            }
        }
        p.tipos.extend(tipos.into_iter().map(|mut t| {
            t.base = t.base.map(|b| b + salto);
            for c in &mut t.campos { if let TipoCampo::Puntero(Some(k)) = &mut c.tipo { *k += salto } }
            t
        }));
    }
    p.sitios.sort();
    if op.archivos {
        if varias && !cmakes.is_empty() {
            let t = format!("cmake_minimum_required(VERSION 3.16)\nproject({} C)\n{}", emitir::nombre_proyecto(&m.nombre), cmakes.iter().map(|c| format!("add_subdirectory({c})\n")).collect::<String>());
            let mut t = t;
            for (a, b) in emitir::hermanas(m) {
                if [a, b].iter().all(|k| cmakes.iter().any(|c| *c == raices[*k].trim_end_matches('/'))) {
                    let _ = std::fmt::Write::write_fmt(&mut t, format_args!("target_link_libraries({} PRIVATE {})\n", raices[a].trim_end_matches('/'), raices[b].trim_end_matches('/')));
                }
            }
            p.archivos.push(ArchivoSalida { ruta: rutas.unica("CMakeLists.txt"), contenido: Contenido::Texto(t) });
        }
        // La comprobación se hace siempre, no solo en las pruebas.
        let mal = comprobar(m, &p);
        p.notas.extend(mal.into_iter().take(50).map(|x| format!("COMPROBACIÓN FALLIDA: {x}")));
        let t = informe::informe(m, &p);
        p.archivos.push(ArchivoSalida { ruta: informe, contenido: Contenido::Texto(t) });
        if !p.renombres.is_empty() {
            let t = informe::nombres(&p);
            p.archivos.push(ArchivoSalida { ruta: tabla, contenido: Contenido::Texto(t) });
        }
        p.archivos.sort_by(|a, b| a.ruta.cmp(&b.ruta));
        // Los sitios citan archivos por posición: se rehacen tras ordenar.
        let pos: FxHashMap<&str, u32> = p.archivos.iter().enumerate().map(|(k, a)| (a.ruta.as_str(), k as u32)).collect();
        let de: FxHashMap<Ref, u32> = p.modulos.iter().filter_map(|x| Some((x, *pos.get(x.archivos.first()?.as_str())?))).flat_map(|(x, k)| x.funciones.iter().map(move |d| (Ref { unidad: x.unidad, dir: *d }, k))).collect();
        p.sitios.iter_mut().for_each(|s| if let Some(k) = de.get(&s.de) { s.archivo = *k });
    }
    p
}

/// Nombre de un módulo, del indicio más firme al más débil.
fn nombrar(i: &Indice, g: &modulos::Grupo, s: &[proposito::Sentido], tipos: &[Tipo], de: &FxHashMap<u64, usize>, usados: &mut Unicos) -> (String, Option<Evidencia>) {
    let n = g.funciones.len();
    let mayoria = |v: &mut Vec<String>| {
        v.sort();
        v.chunk_by(|a, b| a == b).map(|c| (c.len(), &c[0])).max_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(a.1))).map(|(k, x)| (k, x.clone()))
    };
    let (base, e): (String, Option<Evidencia>) = 'x: {
        if let Some(r) = &g.ruta {
            let f = r.rsplit(['/', '\\']).next().unwrap_or(r);
            break 'x (a_nombre(if g.origen == Origen::Biblioteca { f } else { f.rsplit_once('.').map_or(f, |x| x.0) }), None);
        }
        match g.origen { Origen::Arranque => break 'x ("arranque".into(), None), Origen::Biblioteca => break 'x ("biblioteca".into(), None), _ => {} }
        if let Some(k) = i.posicion(i.u.principal).filter(|k| g.funciones.contains(k)) { break 'x ("principal".into(), Some(Evidencia::en(i.f[k as usize].dir, "contiene la función principal"))) }
        // Clase cuyos métodos dominan.
        let mut c: Vec<String> = if de.is_empty() { vec![] } else { g.funciones.iter().filter_map(|k| de.get(&i.f[*k as usize].dir)).map(|k| tipos[*k].nombre.clone()).collect() };
        if let Some((k, x)) = mayoria(&mut c) && k * 3 >= n { break 'x (a_nombre(&x), Some(Evidencia::de(format!("{k} métodos de {x}")))) }
        // Prefijo común de nombres reales.
        let mut c: Vec<String> = g.funciones.iter().map(|k| i.f[*k as usize]).filter(|f| f.origen_nombre == material::OrigenNombre::Real).filter_map(|f| f.nombre.trim_start_matches('_').split_once('_').map(|x| x.0.to_string())).filter(|x| x.len() > 1).collect();
        if let Some((k, x)) = mayoria(&mut c) && k * 2 > n && n > 1 { break 'x (a_nombre(&x), Some(Evidencia::de(format!("{k} funciones se llaman {x}_…")))) }
        let mut c: Vec<String> = g.funciones.iter().filter_map(|k| s[*k as usize].algoritmo).map(String::from).collect();
        if let Some((k, x)) = mayoria(&mut c) && k * 4 >= n { break 'x (x.clone(), Some(Evidencia::de(format!("{k} funciones usan {x}")))) }
        let mut c: Vec<String> = g.funciones.iter().flat_map(|k| &s[*k as usize].usos).map(|u| proposito::categoria(*u).to_string()).collect();
        if let Some((k, x)) = mayoria(&mut c) && k * 3 >= n { break 'x (x.clone(), Some(Evidencia::de(format!("{k} de {n} funciones usan {}", x.replace('_', " "))))) }
        ("modulo".into(), None)
    };
    let base = if base.is_empty() { "modulo".into() } else { base };
    // Los que no dicen nada se numeran desde 1.
    (if base == "modulo" { usados.numera(&base) } else { usados.toma(&base, |_| true) }, e)
}

/// Decide los nombres definitivos. Un nombre nuevo no aparece en ningún texto, ni en las cabeceras habituales.
fn renombres(i: &Indice, s: &[proposito::Sentido], op: &Opciones, p: &mut Proyecto) -> (Vec<String>, emitir::Traduccion) {
    let mut tr = emitir::Traduccion { general: FxHashMap::default(), particular: FxHashMap::default(), dudosas: FxHashSet::default() };
    // Todo nombre visible, y los que aparecen donde no se pueden cambiar con seguridad.
    let textos: Vec<&str> = i.f.iter().map(|f| f.texto.as_str()).chain(i.u.datos.iter().flat_map(|d| [d.definicion.as_str(), d.declaracion.as_str()])).chain([i.u.preludio.as_str()]).collect();
    let (mut usados, fijos) = textos.par_iter().map(|t| {
        let (mut u, mut x): (FxHashSet<&str>, FxHashSet<&str>) = Default::default();
        for (q, r) in piezas(t) {
            match q {
                Pieza::Nombre => { u.insert(&t[r]); }
                Pieza::Ajeno => { x.insert(&t[r]); }
                Pieza::Directiva => { t[r].split(|c: char| !c.is_alphanumeric() && c != '_').for_each(|w| { x.insert(w); }) }
                _ => {}
            }
        }
        (u, x)
    }).reduce(Default::default, |(mut a, mut b), (c, d)| {
        if a.len() < c.len() { let (mut c, mut d) = (c, d); c.extend(a); d.extend(b); return (c, d) }
        a.extend(c);
        b.extend(d);
        (a, b)
    });
    // El preludio no se renombra: lo que declara queda fijo.
    let pre: FxHashSet<&str> = piezas(&i.u.preludio).into_iter().filter(|x| x.0 == Pieza::Nombre).map(|x| &i.u.preludio[x.1]).collect();
    usados.extend(fijos.iter().copied());
    usados.extend(i.u.importaciones.iter().map(|x| x.nombre.as_str()));
    usados.extend(i.f.iter().map(|f| f.nombre.as_str()));
    let mut nuevos = Unicos::default();
    let mut libre = |base: &str| nuevos.toma(base, |r| !usados.contains(r) && es_nombre(r) && !de_cabecera(r));
    let mut veces: FxHashMap<&str, u32> = FxHashMap::default();
    i.f.iter().for_each(|f| *veces.entry(&f.nombre).or_default() += 1);
    let mut finales: Vec<String> = i.f.iter().map(|f| f.nombre.clone()).collect();
    let mut repetido: FxHashSet<u32> = FxHashSet::default();
    let mut ya: FxHashSet<&str> = FxHashSet::default();
    for (k, f) in i.f.iter().enumerate() {
        let de = i.refe(k as u32);
        let fijo = fijos.contains(f.nombre.as_str()) || pre.contains(f.nombre.as_str()) || !es_nombre(&f.nombre);
        if veces[f.nombre.as_str()] > 1 {
            // Funciones distintas con el mismo nombre (privadas de su archivo): la primera lo conserva.
            if ya.insert(&f.nombre) || fijo { continue }
            let n = libre(&f.nombre);
            p.conclusiones.push(Conclusion { sujeto: Sujeto::Funcion(de), tema: Tema::Nombre, texto: format!("se llama {n} para distinguirla"), certeza: Certeza::Hecho, evidencia: vec![Evidencia::en(f.dir, format!("otra función también se llama {}", f.nombre))] });
            p.renombres.push(Renombre { de, antes: f.nombre.clone(), ahora: n.clone(), certeza: Certeza::Hecho, aplicado: true });
            finales[k] = n;
            repetido.insert(k as u32);
            continue;
        }
        let Some(x) = &s[k].nombre else { continue };
        if f.origen_nombre != material::OrigenNombre::Inventado || x.texto == f.nombre { continue }
        let aplicado = op.renombrar.is_some_and(|c| x.certeza <= c) && !fijo;
        let n = libre(&x.texto);
        p.conclusiones.push(Conclusion { sujeto: Sujeto::Funcion(de), tema: Tema::Nombre, texto: format!("podría llamarse {n}"), certeza: x.certeza, evidencia: vec![x.evidencia.clone()] });
        p.renombres.push(Renombre { de, antes: f.nombre.clone(), ahora: n.clone(), certeza: x.certeza, aplicado });
        if aplicado {
            tr.general.insert(f.nombre.clone(), n.clone());
            finales[k] = n;
        }
    }
    // Quien usa una función de nombre repetido la distingue por el destino de sus llamadas.
    if !repetido.is_empty() {
        for k in 0..i.f.len() as u32 {
            let mut m: FxHashMap<&str, FxHashSet<u32>> = FxHashMap::default();
            for a in i.llama[k as usize].iter().chain(&i.cita[k as usize]).map(|x| x.0).chain([k]) {
                let n = i.f[a as usize].nombre.as_str();
                if veces[n] > 1 { m.entry(n).or_default().insert(a); }
            }
            for (n, v) in m {
                // Con dos destinos del mismo nombre el texto no dice cuál es cuál: no se compila.
                if v.len() > 1 { tr.dudosas.insert(k); }
                let a = if v.contains(&k) { k } else { v.iter().copied().min().unwrap_or(k) };
                if repetido.contains(&a) { tr.particular.entry(k).or_default().insert(n.into(), finales[a as usize].clone()); }
            }
        }
        if !tr.dudosas.is_empty() { p.notas.push(format!("{} funciones de {} usan varias funciones del mismo nombre y el texto no permite distinguirlas: quedan como comentario. El motor debe entregar nombres distintos.", tr.dudosas.len(), i.u.nombre)) }
    }
    (finales, tr)
}
