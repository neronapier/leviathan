//! Etapa 2: separar el código propio del arranque, las bibliotecas y lo que añade el compilador.
use crate::grafo::Indice;
use crate::material::*;
use crate::proyecto::*;

pub struct Origenes {
    pub de: Vec<Origen>,
    pub porque: Vec<Option<(Certeza, Evidencia)>>,
}

const ARRANQUE: &[&str] = &[
    "_start", "__libc_start_main", "__libc_csu_init", "__libc_csu_fini", "deregister_tm_clones", "register_tm_clones", "__do_global_dtors_aux", "frame_dummy",
    "_dl_relocate_static_pie", "_init", "_fini", "mainCRTStartup", "WinMainCRTStartup", "__tmainCRTStartup", "__scrt_common_main_seh", "__scrt_common_main", "_DllMainCRTStartup",
    "__security_init_cookie", "__security_check_cookie", "__GSHandlerCheck", "__do_global_ctors", "__do_global_dtors", "_pei386_runtime_relocator", "__main", "atexit",
];

fn por_nombre(n: &str) -> Option<Origen> {
    if ARRANQUE.contains(&n) { return Some(Origen::Arranque) }
    if ["_GLOBAL__sub_I_", "_GLOBAL__sub_D_", "__cxx_global_var_init", "_ZTh", "_ZTv", "_ZTc"].iter().any(|p| n.starts_with(p)) { return Some(Origen::Compilador) }
    // Nombres de la biblioteca estándar de C++ y de su ABI, con y sin descodificar.
    let std = ["_ZNSt", "_ZNKSt", "_ZSt", "_ZNSa", "_ZNSs", "_ZN9__gnu_cxx", "_ZNK9__gnu_cxx", "_ZN10__cxxabiv1", "__cxa_", "__gxx_", "_Unwind_", "std::", "__gnu_cxx::", "core::", "alloc::", "_ZN4core", "_ZN5alloc", "_ZN3std"];
    std.iter().any(|p| n.starts_with(p)).then_some(Origen::Biblioteca)
}

/// Biblioteca a la que pertenece una ruta de fuente, si la ruta lo dice.
pub fn ruta_ajena(r: &str) -> Option<String> {
    let r = r.replace('\\', "/");
    let tras = |m: &str| r.find(m).map(|k| r[k + m.len()..].to_string());
    if let Some(t) = tras("/registry/src/") {
        return t.split('/').nth(1).map(Into::into);
    }
    if r.starts_with("/rustc/") || r.contains("/lib/rustlib/src/") { return Some("biblioteca estándar de Rust".into()) }
    if r.contains("/usr/include/c++/") || r.contains("/include/c++/") || r.contains("/libstdc++-v3/") { return Some("biblioteca estándar de C++".into()) }
    if r.contains("/usr/include/") { return Some("cabeceras del sistema".into()) }
    if r.contains("/vctools/crt/") || r.contains("/minkernel/crts/") { return Some("entorno de ejecución de Visual C++".into()) }
    if r.starts_with("../sysdeps/") || r.contains("/glibc") { return Some("glibc".into()) }
    if let Some(t) = tras("/pkg/mod/") { return t.split('@').next().map(Into::into) }
    if r.contains("/go/src/runtime/") { return Some("entorno de ejecución de Go".into()) }
    ["/third_party/", "/thirdparty/", "/3rdparty/", "/vendor/", "/node_modules/", "/site-packages/"].iter().find_map(|m| tras(m)).and_then(|t| t.split('/').next().map(Into::into))
}

/// Aspecto de ruta de un fuente. Las cabeceras no cuentan: su código aparece en cualquier módulo.
pub fn es_ruta_fuente(s: &str) -> bool {
    s.len() < 300 && !s.contains([' ', '%', '*', '\n', ':', '<', '"']) | (s.as_bytes().get(1) == Some(&b':') && !s.contains(['%', '\n', '*'])) && s.rsplit_once('.').is_some_and(|(a, e)| {
        !a.is_empty() && a.ends_with(|c: char| c.is_alphanumeric() || c == '_') && ["c", "cc", "cpp", "cxx", "rs", "go", "m", "mm", "pas", "f90", "swift", "d", "zig"].contains(&e)
    })
}

pub fn separar(i: &Indice) -> Origenes {
    let n = i.f.len();
    let mut o = Origenes { de: vec![Origen::Propio; n], porque: vec![None; n] };
    fn pon(o: &mut Origenes, k: usize, q: Origen, c: Certeza, e: Evidencia) {
        if o.porque[k].is_none() {
            o.de[k] = q;
            o.porque[k] = Some((c, e));
        }
    }
    let ent = i.posicion(i.u.entrada);
    let pri = i.posicion(i.u.principal);
    for (k, f) in i.f.iter().enumerate() {
        if let Some(b) = &f.biblioteca {
            pon(&mut o, k, Origen::Biblioteca, Certeza::Deducido, Evidencia::en(f.dir, format!("coincide con la firma de {b}")));
        }
        if !matches!(f.origen_nombre, OrigenNombre::Inventado | OrigenNombre::Usuario) && let Some(q) = por_nombre(&f.nombre) {
            pon(&mut o, k, q, Certeza::Deducido, Evidencia::en(f.dir, format!("su nombre es {}", f.nombre)));
        }
        if let Some(b) = f.fuente.as_deref().and_then(ruta_ajena) {
            pon(&mut o, k, Origen::Biblioteca, Certeza::Deducido, Evidencia::en(f.dir, format!("la depuración sitúa su fuente en {b}")));
        }
        // Rutas de fuentes en sus cadenas: solo cuentan si todas son ajenas y de la misma biblioteca.
        let mut rs = f.cadenas.iter().filter_map(|c| i.cadena.get(c)).filter(|s| es_ruta_fuente(s)).map(|s| ruta_ajena(s));
        if let Some(Some(b)) = rs.next() && rs.all(|x| x.as_ref() == Some(&b)) {
            pon(&mut o, k, Origen::Biblioteca, Certeza::Propuesto, Evidencia::en(f.dir, format!("solo cita rutas de {b}")));
        }
        let tm = f.llamadas.iter().filter_map(|l| i.importa(l)).any(|s| s.starts_with("_ITM_") || matches!(s, "__cxa_finalize" | "__gmon_start__"));
        if tm && f.cadenas.is_empty() {
            pon(&mut o, k, Origen::Arranque, Certeza::Deducido, Evidencia::en(f.dir, "llama a la limpieza que añade crtbegin"));
        }
        if let Some(s) = i.seccion(f.dir).filter(|s| matches!(s.nombre.as_str(), ".init" | ".fini")) {
            pon(&mut o, k, Origen::Arranque, Certeza::Hecho, Evidencia::en(f.dir, format!("está en {}, que montan los objetos de arranque", s.nombre)));
        }
    }
    // `frame_dummy`: el inicializador de crtbegin solo salta a la función anterior.
    for (k, f) in i.f.iter().enumerate() {
        let solo = f.tam > 0 && f.tam <= 16 && f.datos.is_empty() && f.accesos.is_empty() && f.cadenas.is_empty() && !f.llamadas.is_empty();
        if solo && i.en_datos[k].is_some() && f.llamadas.iter().all(|l| matches!(l.a, Destino::Funcion(_))) && i.llama[k].iter().all(|x| x.0 as usize != k && o.de[x.0 as usize] == Origen::Arranque && o.porque[x.0 as usize].is_some()) {
            pon(&mut o, k, Origen::Arranque, Certeza::Deducido, Evidencia::en(f.dir, "solo salta a la preparación que añade crtbegin"));
        }
    }
    // Lo que el arranque alcanza con llamadas directas sin pasar por la función principal no puede ser
    // del programa: las bibliotecas no conocen a quien las usa.
    if let (Some(e), Some(p)) = (ent, pri) && e != p {
        pon(&mut o, e as usize, Origen::Arranque, Certeza::Hecho, Evidencia::en(i.f[e as usize].dir, "es el punto de entrada del archivo y no la función principal"));
        // Inicializadores: el arranque los llama por tabla, así que son del programa.
        let mut pila: Vec<u32> = i.llama[e as usize].iter().map(|x| x.0).collect();
        let mut alc: Vec<u32> = vec![];
        let mut visto = vec![false; n];
        while let Some(k) = pila.pop() {
            if k == p || k == e || std::mem::replace(&mut visto[k as usize], true) { continue }
            alc.push(k);
            pon(&mut o, k as usize, Origen::Biblioteca, Certeza::Deducido, Evidencia::en(i.f[k as usize].dir, "el arranque la alcanza con llamadas directas sin pasar por la función principal"));
            pila.extend(i.llama[k as usize].iter().map(|x| x.0));
        }
        // Enlace estático: tras el arranque van los objetos del programa y, al final, las bibliotecas.
        // Lo anterior al arranque son trozos de todos ellos y no informa.
        // La biblioteca empieza donde lo alcanzado se vuelve frecuente: junto a `_start` hay alguna función suelta.
        alc.sort_unstable();
        let denso = alc.windows(16).find(|w| w[0] > e && w[15] - w[0] <= 64).map(|w| w[0]);
        if let Some(lo) = denso && p < lo {
            let zona = (lo as usize..n).filter(|k| o.porque[*k].is_none()).collect::<Vec<_>>();
            // Si desde esa zona se llamara al programa, la suposición sería falsa.
            let contra = zona.iter().chain(alc.iter().map(|x| *x as usize).collect::<Vec<_>>().iter()).filter(|k| i.llama[**k].iter().any(|x| (e..lo).contains(&x.0) && o.porque[x.0 as usize].is_none())).count();
            if contra * 50 <= zona.len() + alc.len() {
                for k in zona {
                    pon(&mut o, k, Origen::Biblioteca, Certeza::Propuesto, Evidencia::en(i.f[lo as usize].dir, "está detrás de donde empiezan las funciones de biblioteca que usa el arranque; el enlazador coloca las bibliotecas al final"));
                }
            }
        }
    }
    // Solo la usan bibliotecas.
    let mut falta: Vec<u32> = i.llamada_por.iter().enumerate().map(|(k, v)| v.iter().filter(|x| **x != k as u32).count() as u32).collect();
    let libre = |k: usize| i.citada_por[k].is_empty() && i.en_datos[k].is_none() && !i.llamada_por[k].is_empty();
    let exp: rustc_hash::FxHashSet<u64> = i.u.exportaciones.iter().map(|e| e.dir).collect();
    let mut pila: Vec<usize> = (0..n).filter(|k| matches!(o.de[*k], Origen::Biblioteca | Origen::Arranque)).collect();
    while let Some(k) = pila.pop() {
        for (a, _) in &i.llama[k] {
            let a = *a as usize;
            if a == k { continue }
            falta[a] -= 1;
            if falta[a] == 0 && o.porque[a].is_none() && libre(a) && Some(a as u32) != pri && !exp.contains(&i.f[a].dir) {
                pon(&mut o, a, Origen::Biblioteca, Certeza::Deducido, Evidencia::en(i.f[k].dir, "solo la llaman funciones de biblioteca"));
                pila.push(a);
            }
        }
    }
    o
}
