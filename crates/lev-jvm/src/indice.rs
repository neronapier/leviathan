//! Índice de firmas de una biblioteca: lo que se necesita saber de sus clases para escribir código que las use.
//! `mundo` lo lee; lo escriben `examples/indice_jdk.rs` y, en la edición libre, el propio programa desde el JDK del equipo.
use crate::modelo::{Clase, acc};
use crate::tipos::a_desc;
use std::collections::BTreeMap;
use std::fmt::Write;

/// Lo que se guarda del JDK.
pub const DEL_JDK: [&str; 7] = ["java/", "javax/", "org/w3c/", "org/xml/", "org/ietf/", "com/sun/net/httpserver/", "sun/misc/"];

/// Cuántas clases entran y el texto, siempre en el mismo orden.
pub fn texto(todas: impl IntoIterator<Item = Clase>, prefijos: &[&str]) -> (usize, String) {
    let mut clases = BTreeMap::new();
    for c in todas {
        let n = c.nombre.to_string();
        if prefijos.iter().any(|x| n.starts_with(x)) && c.encierra.is_none() && !c.es(acc::SYNTHETIC) {
            clases.insert(n, c);
        }
    }
    let mut o = String::new();
    for (n, c) in &clases {
        let firma = c.firma.as_deref().map(String::from).unwrap_or_else(|| {
            let mut s = format!("L{};", c.superc.as_deref().unwrap_or("java/lang/Object"));
            c.interfaces.iter().for_each(|i| s += &format!("L{i};"));
            s
        });
        let yo = c.info_interna();
        let (ext, simple) = yo.and_then(|i| Some((i.externa.as_deref()?, i.simple.as_deref()?))).unwrap_or(("-", "-"));
        let est = yo.is_none_or(|i| i.acceso & (acc::STATIC | acc::INTERFACE) != 0) as u8;
        let acceso = yo.map(|i| i.acceso).unwrap_or(c.acceso);
        let _ = writeln!(o, "C {n} {acceso:x} {firma} {ext} {simple} {est} {}", c.permitidas.join(","));
        for f in &c.campos {
            if f.acceso & (acc::PUBLIC | acc::PROTECTED) != 0 && !f.es(acc::SYNTHETIC) {
                let mut d = String::new();
                a_desc(&f.desc, &mut d);
                let _ = writeln!(o, "F {} {d} {} {:x}", f.nombre, f.firma.as_deref().unwrap_or("-"), f.acceso);
            }
        }
        for m in &c.metodos {
            if m.acceso & (acc::PUBLIC | acc::PROTECTED) != 0 && (!m.es(acc::SYNTHETIC) || m.nombre.ends_with("$default")) && &*m.nombre != "<clinit>" {
                let _ = writeln!(o, "M {} {} {} {:x} {}", m.nombre, m.desc, m.firma.as_deref().unwrap_or("-"), m.acceso, m.lanza.join(","));
            }
        }
        for i in &c.internas {
            if i.externa.as_ref() == Some(&c.nombre.0) && i.acceso & acc::SYNTHETIC == 0 && let Some(s) = &i.simple {
                let _ = writeln!(o, "I {s} {}", i.nombre);
            }
        }
    }
    (clases.len(), o)
}
