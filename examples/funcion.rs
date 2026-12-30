//! `funcion binario [nombre o dirección...]`: C y nivel de cada función pedida; sin nombres, solo los niveles de todas.
//! `funcion --firmas binario`: dirección, nivel, si se avisa de algo que no sea falta de evidencia, y su declaración.
use leviathan::{nativo, verificar::Opciones};
fn main() -> anyhow::Result<()> {
    let mut a: Vec<String> = std::env::args().skip(1).collect();
    let firmas = a.first().is_some_and(|x| x == "--firmas");
    if firmas { a.remove(0); }
    anyhow::ensure!(!a.is_empty(), "uso: funcion [--firmas] binario [función...]");
    let q = a.split_off(1);
    let (p, i, _) = nativo::decompilar(&std::fs::read(&a[0])?, "x", &Opciones::default(), &Default::default())?;
    for (f, i) in p.funciones.iter().zip(&i) {
        if firmas {
            let c = f.c.as_deref().unwrap_or_default();
            let d = c.lines().find(|l| l.contains(&format!("{}(", f.id)) && !l.starts_with(' ') && !l.ends_with(';')).unwrap_or("?");
            let avisa = i.diverge || i.limitaciones.iter().any(|l| !["las entradas ", "solo ", "no se ha visto "].iter().any(|x| l.starts_with(x)) && !l.contains("comparaciones sin probar"));
            println!("{:x} {:?} {} {d}", f.dir, i.nivel, if avisa { "avisa" } else { "calla" });
            continue;
        }
        let pedida = q.iter().any(|n| *n == f.nombre || *n == f.id || *n == format!("{:x}", f.dir));
        if pedida || q.is_empty() { println!("{} {:x} {:?}{} {} {}", f.id, f.dir, i.nivel, if i.diverge { " INCORRECTA" } else { "" }, i.contraejemplo.clone().unwrap_or_default(), i.limitaciones.join("; ")) }
        if pedida { println!("{}", f.c.as_deref().or(f.error.as_deref()).unwrap_or("?")) }
    }
    Ok(())
}
