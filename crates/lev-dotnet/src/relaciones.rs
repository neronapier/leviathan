//! Lo que dicen los metadatos y el IL: qué hay, quién llama a quién y quién usa qué.
//!
//! Lo que inventa el compilador (clases de cierre, máquinas de estados, campos de propiedades automáticas) no aparece en
//! el C#: su código se atribuye al método en que está escrito.
use crate::il::{leer, Oper};
use crate::meta::t;
use crate::modulo::{misma_forma, Modulo};
use crate::nombres::Nombres;
use crate::tipos::*;
use lev_comun::grafo::{lugares::{declaraciones, Buscado}, Certeza, Clase, Frontera, Fuente, Obra, Relacion, NADA};
use lev_comun::Archivo;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};

const VIRTUAL: u32 = 0x40;
const FINAL: u32 = 0x20;
const ABSTRACTO: u32 = 0x400;
const SELLADO: u32 = 0x100;

enum Cita {
    Metodo { def: u32, decl: Tipo, nombre: String, que: Relacion, fija: bool, crea: bool },
    Campo { def: u32, decl: Tipo, nombre: String, que: Relacion },
    Tipo(Tipo),
    Texto(String),
}

fn citas(m: &Modulo, f: u32) -> Vec<Cita> {
    let mut v = vec![];
    let Ok(c) = leer(&m.pe, m.meta.celda(t::METHOD, f, 0)) else { return v };
    for i in &c.instrs {
        let Oper::Token(k) = i.arg else { continue };
        let metodo = |que, fija, crea| m.metodo(k).map(|r| Cita::Metodo { def: r.def, nombre: r.nombre.to_string(), decl: r.decl, que, fija, crea });
        let campo = |que| m.campo(k).map(|r| Cita::Campo { def: r.def, nombre: r.nombre.to_string(), decl: r.decl, que });
        match i.op {
            0x27 | 0x28 => v.extend(metodo(Relacion::Llama, true, false)),
            0x73 => v.extend(metodo(Relacion::Llama, true, true)),
            0x6F => v.extend(metodo(Relacion::Llama, false, false)),
            0xFE06 => v.extend(metodo(Relacion::Cita, true, false)),
            0xFE07 => v.extend(metodo(Relacion::Cita, false, false)),
            0x7B | 0x7E => v.extend(campo(Relacion::Lee)),
            0x7D | 0x80 => v.extend(campo(Relacion::Escribe)),
            0x7C | 0x7F => v.extend(campo(Relacion::Cita)),
            0x72 => v.push(Cita::Texto(String::from_utf16_lossy(&m.meta.cadena_usuario(k & 0xffffff)))),
            0xD0 => match (k >> 24) as usize {
                t::FIELD => v.extend(campo(Relacion::Cita)),
                t::METHOD => v.extend(metodo(Relacion::Cita, true, false)),
                _ => v.push(Cita::Tipo(m.token_tipo(k))),
            },
            // Encajar un valor no dice nada que no digan los demás usos.
            0x74 | 0x75 | 0x79 | 0x8C | 0x8D | 0xA5 | 0xFE15 => v.push(Cita::Tipo(m.token_tipo(k))),
            _ => {}
        }
    }
    v.extend(c.manejadores.iter().filter_map(|x| if let crate::il::ClaseManejador::Captura(k) = x.clase { Some(Cita::Tipo(m.token_tipo(k))) } else { None }));
    v
}

/// La identidad de cada cosa en el grafo, por su fila. Sale de los nombres que trae el programa: se calcula antes de poner los
/// del usuario.
#[derive(Default)]
pub struct Ids {
    pub tipo: Vec<String>,
    pub metodo: Vec<String>,
    pub campo: Vec<String>,
}
pub fn identidades(m: &Modulo) -> Ids {
    let me = &m.meta;
    let mut r = Ids { tipo: vec![String::new(); m.n_tipos() as usize + 1], metodo: vec![String::new(); me.filas(t::METHOD) as usize + 1], campo: vec![String::new(); me.filas(t::FIELD) as usize + 1] };
    let mut vistos: HashSet<String> = HashSet::new();
    for d in 1..=m.n_tipos() {
        // Los tipos genéricos llevan su aridad: `Lista` y `Lista<T>` son distintos.
        let id = m.nom_def(d).completo();
        let id = if vistos.insert(id.clone()) { id } else { format!("{id}~{d:x}") };
        let mut veces: HashMap<&str, u32> = HashMap::new();
        for f in m.metodos_de(d) {
            let s = me.texto(t::METHOD, f, 3);
            // Lo que no se enseña no cuenta.
            if s.starts_with('<') || me.celda(t::METHOD, f, 1) & 3 == 3 { continue }
            let k = veces.entry(s).or_default();
            *k += 1;
            r.metodo[f as usize] = if *k > 1 { format!("f@{id}.{s}~{k}") } else { format!("f@{id}.{s}") };
        }
        for f in m.campos_de(d) { r.campo[f as usize] = format!("k@{id}.{}", me.texto(t::FIELD, f, 1)); }
        r.tipo[d as usize] = format!("t@{id}");
    }
    r
}

pub fn grafo(m: &Modulo, n: &Nombres, ids: &Ids) -> (Obra, HashMap<u32, Vec<Buscado>>) {
    let me = &m.meta;
    let mut o = Obra::default();
    let seg = Certeza::Segura;
    let (nt, nm, nf) = (m.n_tipos(), me.filas(t::METHOD), me.filas(t::FIELD));
    // Un nombre con «<» solo lo puede poner el compilador.
    let mut inventado = vec![false; nt as usize + 1];
    for d in 1..=nt {
        let mut x = d;
        while x != 0 {
            let s = me.texto(t::TYPEDEF, x, 1);
            if s.starts_with('<') && s != "<Module>" { inventado[d as usize] = true }
            x = m.padre[x as usize];
        }
    }
    let oculto = |f: u32| inventado[m.duenio_metodo[f as usize] as usize] || me.texto(t::METHOD, f, 3).starts_with('<');
    let mut nodo_t = vec![NADA; nt as usize + 1];
    let mut ruta: Vec<(String, u32)> = vec![(String::new(), 0); nt as usize + 1];
    for d in 1..=nt {
        let (mut p, mut x) = (vec![n.tipo[d as usize].clone()], d);
        while m.padre[x as usize] != 0 { x = m.padre[x as usize]; p.push(n.tipo[x as usize].clone()) }
        p.reverse();
        ruta[d as usize] = (p.join("."), x);
    }
    let espacio = |d: u32| m.nom_def(ruta[d as usize].1).ns.to_string();
    let completo = |d: u32| { let e = espacio(d); if e.is_empty() { ruta[d as usize].0.clone() } else { format!("{e}.{}", ruta[d as usize].0) } };
    for d in 1..=nt {
        if inventado[d as usize] || d == 1 && m.metodos_de(1).next().is_none() && m.campos_de(1).next().is_none() { continue }
        nodo_t[d as usize] = o.nodo(if m.es_enum(&m.tipo_propio(d)) == Some(true) { Clase::Tipo } else { Clase::Clase }, &ids.tipo[d as usize], &completo(d));
    }
    let mut buscados: HashMap<u32, Vec<Buscado>> = HashMap::new();
    let (mut nodo_m, mut nodo_f) = (vec![NADA; nm as usize + 1], vec![NADA; nf as usize + 1]);
    for d in 1..=nt {
        let nd = nodo_t[d as usize];
        if nd == NADA { continue }
        let (cl, raiz) = ruta[d as usize].clone();
        let p = m.padre[d as usize];
        if p != 0 { o.contiene(nodo_t[p as usize], nd, Fuente::Formato) } else if !espacio(d).is_empty() { let e = espacio(d); let k = o.nodo(Clase::Modulo, &format!("m@{e}"), &e); o.contiene(k, nd, Fuente::Formato) }
        let mios = buscados.entry(raiz).or_default();
        let simple = n.tipo[d as usize].clone();
        mios.push(Buscado { clase: cl.strip_suffix(&simple).unwrap_or("").trim_end_matches('.').into(), nombre: simple.clone(), params: NADA, nodo: nd });
        for f in m.metodos_de(d) {
            // Los de un delegado los pone el entorno de ejecución.
            if oculto(f) || me.celda(t::METHOD, f, 1) & 3 == 3 { continue }
            let original = me.texto(t::METHOD, f, 3);
            let nom = if original.starts_with('.') { original } else { &n.metodo[f as usize] };
            let x = o.nodo(Clase::Funcion, &ids.metodo[f as usize], &format!("{}.{nom}", completo(d)));
            o.contiene(nd, x, Fuente::Formato);
            nodo_m[f as usize] = x;
            let (nombre, params) = match m.accesores.get(&f) {
                Some(_) => (n.metodo[f as usize].split_once('_').map_or("", |x| x.1).to_string(), NADA),
                None if original.starts_with('.') => (simple.clone(), m.firma_metodo(f).map_or(NADA, |x| x.params.len() as u32)),
                None => (n.metodo[f as usize].clone(), m.firma_metodo(f).map_or(NADA, |x| x.params.len() as u32)),
            };
            mios.push(Buscado { clase: cl.clone(), nombre, params, nodo: x });
        }
        for f in m.campos_de(d) {
            let s = me.texto(t::FIELD, f, 1);
            if s.starts_with('<') || s == "value__" { continue }
            let x = o.nodo(Clase::Campo, &ids.campo[f as usize], &format!("{}.{}", completo(d), n.campo[f as usize]));
            o.contiene(nd, x, Fuente::Formato);
            nodo_f[f as usize] = x;
            mios.push(Buscado { clase: cl.clone(), nombre: n.campo[f as usize].clone(), params: NADA, nodo: x });
        }
    }
    let fuera = |o: &mut Obra, s: &str| o.nodo(Clase::Importacion, &format!("i@{s}"), s);
    let nombre_de = |x: &Tipo| x.nom().map(|n| n.completo()).or_else(|| x.nombre_primitivo().map(|p| format!("System.{p}")));
    // Los tipos que nombra otro, con sus argumentos; los del entorno básico no dicen nada.
    let tipos = |o: &mut Obra, x: &Tipo, ajenos: bool| {
        let mut v = vec![];
        x.alguno(&mut |x| {
            if let Some(q) = x.nom() {
                if q.def != 0 { v.push(nodo_t[q.def as usize]) } else if ajenos { v.push(fuera(o, &q.completo())) }
            }
            false
        });
        v.retain(|k| *k != NADA);
        v.sort_unstable();
        v.dedup();
        v
    };

    // Herencia de clases y de métodos.
    let mut redefinido: HashSet<u32> = HashSet::new();
    for d in (1..=nt).filter(|d| nodo_t[*d as usize] != NADA) {
        let i = m.info_def(d);
        for b in i.base.iter().chain(&i.interfaces) {
            let Some(q) = b.nom() else { continue };
            let k = if q.def != 0 { nodo_t[q.def as usize] } else if &*q.ns == "System" && matches!(&*q.nombre, "Object" | "ValueType" | "Enum" | "MulticastDelegate") { NADA } else { fuera(&mut o, &q.completo()) };
            if k != NADA { o.une(nodo_t[d as usize], Relacion::Hereda, k, seg, Fuente::Formato) }
        }
        let mut pares: Vec<(u32, u32)> = vec![];
        let explicitos = m.implementaciones.get(&d).map_or(&[][..], |v| v);
        for f in explicitos {
            let de = |c| { let (tb, r) = me.codificada(t::METHODIMPL, *f, c); m.metodo((tb as u32) << 24 | r).map_or(0, |x| x.def) };
            pares.push((de(1), de(2)));
        }
        for f in m.metodos_de(d).filter(|f| me.celda(t::METHOD, *f, 2) & VIRTUAL != 0) {
            if let Ok(x) = m.redefinido(f) && x.fila != 0 && me.celda(t::METHOD, f, 2) & 0x100 == 0 { pares.push((f, x.fila)) }
            let Some(firma) = m.firma_metodo(f) else { continue };
            for b in &i.interfaces {
                let Some(q) = b.nom().filter(|q| q.def != 0 && q.def != d) else { continue };
                pares.extend(m.metodos_de(q.def).filter(|g| me.texto(t::METHOD, *g, 3) == me.texto(t::METHOD, f, 3) && m.firma_metodo(*g).is_some_and(|x| misma_forma(&firma, &x, b.args()))).map(|g| (f, g)));
            }
        }
        for (a, b) in pares {
            let (x, y) = (nodo_m.get(a as usize).copied().unwrap_or(NADA), nodo_m.get(b as usize).copied().unwrap_or(NADA));
            if x != NADA && y != NADA && x != y { redefinido.insert(b); o.une(x, Relacion::Hereda, y, seg, Fuente::Formato) }
        }
    }
    for f in (1..=nf).filter(|f| nodo_f[*f as usize] != NADA) {
        for k in tipos(&mut o, &m.tipo_campo(f), false) { if Some(k) != m.duenio_campo.get(f as usize).map(|d| nodo_t[*d as usize]) { o.une(nodo_f[f as usize], Relacion::Usa, k, seg, Fuente::Formato) } }
    }
    // Funciones de bibliotecas nativas.
    for f in 1..=me.filas(t::IMPLMAP) {
        let (tb, x) = me.codificada(t::IMPLMAP, f, 1);
        let Some(k) = nodo_m.get(x as usize).copied().filter(|k| tb == t::METHOD && *k != NADA) else { continue };
        let (s, b) = (me.texto(t::IMPLMAP, f, 2), me.texto(t::MODULEREF, me.celda(t::IMPLMAP, f, 3), 0));
        let q = fuera(&mut o, &format!("{b}!{s}"));
        o.une(k, Relacion::Enlaza, q, seg, Fuente::Formato);
        // Sin `ExactSpelling` también vale la variante de cada juego de caracteres.
        let nombres = [s.to_string(), format!("{s}W"), format!("{s}A")].into_iter().take(if me.celda(t::IMPLMAP, f, 0) & 1 != 0 { 1 } else { 3 }).collect();
        o.fronteras.push(Frontera { nodo: q, biblioteca: b.into(), nombres, java: None });
    }
    for f in 1..=me.filas(t::MANIFESTRESOURCE) { let s = me.texto(t::MANIFESTRESOURCE, f, 2); o.nodo(Clase::Recurso, &format!("r@{s}"), s); }

    let cs: Vec<Vec<Cita>> = (0..=nm).into_par_iter().map(|f| if f == 0 { vec![] } else { citas(m, f) }).collect();
    // Quién contiene en el C# el código de cada método inventado: quien lo cita o, si nadie, quien usa su clase.
    let de_tipo = |x: &Tipo| x.nom().map_or(0, |q| q.def).min(nt);
    let (mut dueno, mut de_clase): (Vec<u32>, HashMap<u32, u32>) = (vec![0; nm as usize + 1], HashMap::new());
    for f in 1..=nm {
        let mio = m.duenio_metodo[f as usize];
        for c in &cs[f as usize] {
            let d = match c { Cita::Metodo { decl, .. } | Cita::Campo { decl, .. } => de_tipo(decl), Cita::Tipo(x) => de_tipo(x), _ => 0 };
            if d != 0 && d != mio && inventado[d as usize] { de_clase.entry(d).or_insert(f); }
            if let Cita::Metodo { def, .. } = c && *def != 0 && *def != f && oculto(*def) && dueno[*def as usize] == 0 { dueno[*def as usize] = f }
        }
    }
    let quien = |f: u32| {
        let mut x = f;
        for _ in 0..32 {
            if !oculto(x) { return x }
            let d = m.duenio_metodo[x as usize];
            x = match dueno[x as usize] { 0 => de_clase.get(&d).copied().unwrap_or(0), y => y };
            if x == 0 { return 0 }
        }
        0
    };
    for f in 1..=nm {
        let de = quien(f);
        let propio = de == f;
        // Los constructores de lo inventado no tienen nada escrito.
        if de == 0 || !propio && me.texto(t::METHOD, f, 3).starts_with('.') { continue }
        let x = nodo_m[de as usize];
        if x == NADA { continue }
        if propio && let Some(s) = m.firma_metodo(f) {
            for p in s.params.iter().chain([&s.ret]) { for k in tipos(&mut o, p, false) { o.une(x, Relacion::Usa, k, seg, Fuente::Formato) } }
        }
        for c in &cs[f as usize] {
            match c {
                Cita::Metodo { def, decl, nombre, que, fija, crea } => {
                    let d = de_tipo(decl);
                    if *crea { for k in tipos(&mut o, decl, false) { o.une(x, Relacion::Usa, k, seg, Fuente::Codigo) } }
                    if d != 0 {
                        let y = nodo_m.get(*def as usize).copied().unwrap_or(NADA);
                        if y == NADA { continue }
                        let (b, bt) = (me.celda(t::METHOD, *def, 2), me.celda(t::TYPEDEF, d, 0));
                        let abierta = !fija && b & VIRTUAL != 0 && b & FINAL == 0 && bt & SELLADO == 0 && (b & ABSTRACTO != 0 || redefinido.contains(def));
                        o.une(x, *que, y, if abierta { Certeza::Deducida } else { seg }, Fuente::Codigo);
                    } else if let Some(s) = nombre_de(decl).filter(|s| s != "System.Object" || nombre != ".ctor") {
                        // Los ayudantes de `async` y de las secuencias no están en el C#.
                        if !propio && s.starts_with("System.Runtime.CompilerServices.") { continue }
                        let y = fuera(&mut o, &format!("{s}.{nombre}"));
                        o.une(x, *que, y, seg, Fuente::Codigo);
                    }
                }
                Cita::Campo { def, decl, nombre, que } => {
                    if de_tipo(decl) != 0 {
                        let y = nodo_f.get(*def as usize).copied().unwrap_or(NADA);
                        if y != NADA { o.une(x, *que, y, seg, Fuente::Codigo) }
                    } else if let Some(s) = nombre_de(decl) { let y = fuera(&mut o, &format!("{s}.{nombre}")); o.une(x, *que, y, seg, Fuente::Codigo) }
                }
                Cita::Tipo(y) => for k in tipos(&mut o, y, true) { o.une(x, Relacion::Usa, k, seg, Fuente::Codigo) },
                Cita::Texto(s) => if !s.is_empty() { let k = o.cadena(s); o.une(x, Relacion::Cita, k, seg, Fuente::Codigo) },
            }
        }
    }
    (o, buscados)
}

pub fn situar(o: &mut Obra, archivos: &[Archivo], buscados: &HashMap<u32, Vec<Buscado>>, rutas: &HashMap<String, u32>) {
    let de = |a: &Archivo| rutas.get(&a.ruta).and_then(|d| buscados.get(d));
    let vs: Vec<_> = archivos.par_iter().map(|a| if de(a).is_some() { declaraciones(&a.texto) } else { vec![] }).collect();
    for (a, l) in archivos.iter().zip(vs) {
        let n = o.archivo(&a.ruta);
        if let Some(b) = de(a) { o.situar_en(n, &l, b) }
    }
}
