//! Vuelca lo que se ha deducido de un binario: `volcar <archivo> [pdb]`.
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let b = std::fs::read(&a[0]).unwrap();
    let p = a.get(1).map(|p| std::fs::read(p).unwrap());
    let x = lev_binario::cargar_con_pdb(&b, p.as_deref()).unwrap();
    println!("{:?} {:?} base {:#x} entrada {:x?} notas {:?}", x.formato, x.arquitectura, x.base, x.entrada, x.notas);
    for r in &x.regiones {
        println!("R {:x} {:x} {:x} {}{}{} {}", r.dir, r.datos.len(), r.tam, if r.r { "r" } else { "-" }, if r.w { "w" } else { "-" }, if r.x { "x" } else { "-" }, r.nombre);
    }
    for i in &x.importaciones {
        println!("I {} {} {:x?} {:x?}", i.nombre, i.biblioteca, i.ranura, i.trampolin);
    }
    for f in &x.funciones {
        println!("F {:x} {:x?} {:?} {}{}", f.dir, f.fin, f.origen, f.nombre.as_deref().unwrap_or("?"), if f.no_retorna { " NORETORNA" } else { "" });
    }
    for f in &x.fragmentos {
        println!("T {:x} {:x?} de {:x?}", f.dir, f.fin, f.padre);
    }
    for c in &x.cadenas {
        println!("C {:x} {:?}", c.dir, c.texto);
    }
}
