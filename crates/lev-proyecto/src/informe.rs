//! `INFORME.md` y la tabla de nombres.
use crate::material::*;
use crate::proyecto::*;
use std::fmt::Write;

fn limpio(s: &str) -> String {
    s.chars().take(300).map(|c| match c { '|' | '`' | '<' | '>' | '*' | '[' | ']' | '#' => ' ', c if c.is_control() => ' ', c => c }).collect()
}
fn evid(e: &[Evidencia]) -> String {
    e.iter().take(3).map(|e| match e.donde { Some(d) => format!("{} ({d:#x})", limpio(&e.que)), None => limpio(&e.que) }).collect::<Vec<_>>().join("; ")
}

pub fn informe(m: &Material, p: &Proyecto) -> String {
    const TOPE: usize = 200;
    let mut s = format!("# {}\n\nProyecto reconstruido por Leviathan. Cada conclusión indica su certeza: **hecho** (está en el archivo), **deducido** (se sigue de hechos) o **propuesto** (indicio que puede ser falso).\n", limpio(&p.nombre));
    let corte = |s: &mut String, n: usize| if n > TOPE { let _ = writeln!(s, "\n… y {} más.", n - TOPE); };
    let _ = writeln!(s, "\n## Material\n\n| Unidad | Lenguaje | Funciones | Archivos |\n|---|---|---:|---:|");
    for u in &m.unidades { let _ = writeln!(s, "| {} | {} | {} | {} |", limpio(&u.nombre), limpio(&u.lenguaje), u.funciones.len(), u.archivos.len()); }
    if !p.notas.is_empty() {
        s.push_str("\n## Lo que falta\n\n");
        p.notas.iter().for_each(|n| { let _ = writeln!(s, "- {}", limpio(n)); });
    }
    if !p.modulos.is_empty() {
        s.push_str("\n## Módulos\n\n| Módulo | Contenido | Funciones | Usa | Certeza | Evidencia |\n|---|---|---:|---|---|---|\n");
        let mut ev: Vec<&[Evidencia]> = vec![&[]; p.modulos.len()];
        for c in &p.conclusiones { if let (Sujeto::Modulo(k), Tema::Modulo) = (&c.sujeto, c.tema) { ev[*k as usize] = &c.evidencia } }
        for (x, e) in p.modulos.iter().zip(ev).take(TOPE) {
            let q = match x.origen { Origen::Propio => "propio", Origen::Arranque => "arranque", Origen::Biblioteca => "biblioteca", Origen::Compilador => "compilador" };
            let usa: Vec<&str> = x.usa.iter().take(6).map(|k| p.modulos[*k as usize].nombre.as_str()).collect();
            let _ = writeln!(s, "| {} | {q} | {} | {}{} | {} | {} |", x.nombre, x.funciones.len(), usa.join(", "), if x.usa.len() > 6 { "…" } else { "" }, x.certeza.texto(), evid(e));
        }
        corte(&mut s, p.modulos.len());
    }
    let mut tabla = |t: &str, tema: Tema, sin_tipicos: bool| {
        let v: Vec<&Conclusion> = p.conclusiones.iter().filter(|c| c.tema == tema && !(sin_tipicos && c.certeza == Certeza::Propuesto && c.evidencia.len() < 2)).collect();
        if v.is_empty() { return }
        let _ = writeln!(s, "\n## {t}\n\n| Dónde | Conclusión | Certeza | Evidencia |\n|---|---|---|---|");
        for c in v.iter().take(TOPE) {
            let d = match &c.sujeto {
                Sujeto::Funcion(r) | Sujeto::Dato(r) => format!("{:#x}", r.dir),
                Sujeto::Modulo(k) => p.modulos[*k as usize].nombre.clone(),
                Sujeto::Tipo(k) => p.tipos.get(*k as usize).map_or(String::new(), |t| t.nombre.clone()),
                Sujeto::Unidad(k) => limpio(&m.unidades[*k as usize].nombre),
                Sujeto::Proyecto => "proyecto".into(),
            };
            let _ = writeln!(s, "| {d} | {} | {} | {} |", limpio(&c.texto), c.certeza.texto(), evid(&c.evidencia));
        }
        corte(&mut s, v.len());
    };
    tabla("Código ajeno", Tema::Origen, false);
    tabla("Propósito", Tema::Proposito, false);
    tabla("Tipos", Tema::Tipo, true);
    let r = &p.relaciones;
    let _ = writeln!(s, "\n## Relaciones\n\n- {} aristas entre funciones, {} grupos recursivos, {} entradas.\n- {} funciones sin uso conocido: no se ha visto quién las llama ni dónde se guarda su dirección, lo que no prueba que sobren.\n- {} dependencias entre archivos.", r.aristas.len(), r.ciclos.len(), r.entradas.len(), r.sin_uso_conocido.len(), r.archivos.len());
    if !p.renombres.is_empty() {
        let _ = writeln!(s, "\n## Nombres\n\n{} nombres propuestos, {} aplicados en el código. La correspondencia completa está en `nombres.tsv`.", p.renombres.len(), p.renombres.iter().filter(|x| x.aplicado).count());
    }
    s
}

pub fn nombres(p: &Proyecto) -> String {
    let mut ev: rustc_hash::FxHashMap<Ref, &Conclusion> = Default::default();
    for c in &p.conclusiones { if let (Sujeto::Funcion(r), Tema::Nombre) = (&c.sujeto, c.tema) { ev.insert(*r, c); } }
    let mut s = String::from("unidad\tdireccion\tantes\tahora\tcerteza\taplicado\tevidencia\n");
    for x in &p.renombres {
        let _ = writeln!(s, "{}\t{:#x}\t{}\t{}\t{}\t{}\t{}", x.de.unidad, x.de.dir, limpio(&x.antes), x.ahora, x.certeza.texto(), if x.aplicado { "si" } else { "no" }, ev.get(&x.de).map_or(String::new(), |c| evid(&c.evidencia)));
    }
    s
}
